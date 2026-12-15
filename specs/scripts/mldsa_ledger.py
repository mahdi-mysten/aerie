#!/usr/bin/env python3
"""ML-DSA aggregation ledger: PIOP work plan and PCS catalog audit.

Two independent parts, both checked by `--check`:

1. The PIOP event plan of `specs/mldsa.md` Section 6 for ML-DSA-44 and
   ML-DSA-65 at every padded record count, with the extraction-tree debit and
   the work bits of every field site. The rule is the one of `falcon.md`
   Section 10.1, evaluated with exact rationals over |K| = (2^64 - 59)^2.
   `--work-plan` prints the plan in the line format the Rust test
   `work_plan_matches_the_ledger_script` compares against.

2. The audit of the eight ML-DSA catalog rows in
   `mldsa_pcs_catalog_audit.json`, written by the catalog harness from the
   schedules the runtime loads. Provenance, structure, SIS table identities,
   SIS occurrences and the conditional CWSS sums are checked with the
   functions of `falcon_msis_audit.py`, unchanged. As there, Akita's
   estimator gate is not turned into a concrete MSIS advantage.

`--tables` prints the Markdown tables of `specs/mldsa-ledger.md`; `--check`
also fails when the document's tables are stale.
"""

import json
import math
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

import falcon_msis_audit as audit

HERE = Path(__file__).resolve().parent
REPORT = HERE / "mldsa_pcs_catalog_audit.json"
LEDGER = HERE.parent / "mldsa-ledger.md"
BEGIN = "<!-- BEGIN MLDSA LEDGER TABLES -->"
END = "<!-- END MLDSA LEDGER TABLES -->"
FAMILY = "aerie_fp64_signed_width4_mldsa"

P = 2**64 - 59
K_FIELD = P * P
MAX_RECORDS = 256
COEFFICIENT_VARS = 8
NONCE_SLACK_BITS = 7

# FIPS 204 Table 1 rows and the quotient digit count of mldsa.md Section 3.
SETS = {
    44: {"k": 4, "l": 4, "v_digits": 7},
    65: {"k": 6, "l": 5, "v_digits": 8},
}
# Sumcheck degree and coefficients sent per round, stages one to three.
STAGES = (("stage1", 3, 3), ("stage2", 5, 4), ("stage3", 3, 3))
PCS_NUM_VARS = (13, 14, 15, 16)


def source_count(parameter_set):
    """Digit tables: Z and Zbar (5 l each), A and B (5 k each), S (k),
    V (v_digits k), Sigma (2)."""
    row = SETS[parameter_set]
    return 10 * row["l"] + 11 * row["k"] + row["v_digits"] * row["k"] + 2


def work_bits(debit):
    """Least g >= 0 with 2^128 * debit / |K| <= 2^g, in exact rationals."""
    if debit == 0:
        return 0
    target = Fraction(2**128 * debit, K_FIELD)
    bits = 0
    while (1 << bits) < target:
        bits += 1
    return bits


def padded_counts():
    return [1 << e for e in range(MAX_RECORDS.bit_length())]


def events(parameter_set, padded):
    """Ordered events as (site, kind, atoms, bytes, debit). A challenge
    vector with no element draws nothing and carries no work."""
    row = SETS[parameter_set]
    sources = source_count(parameter_set)
    d_sig = padded.bit_length() - 1
    rounds = COEFFICIENT_VARS + d_sig
    gammas = (sources, 2 * sources, sources + row["l"] + row["k"] + 2)
    terminals = (2 * sources, sources, sources)
    out = [
        ("instance", "absorb", 1, 163, 0),
        ("commit", "absorb", 32, 256, 0),
        ("tau/range", "challenge", rounds, 16 * rounds, rounds),
        ("tau/ring", "challenge", rounds, 16 * rounds, rounds),
        ("psi", "challenge", row["k"], 16 * row["k"], row["k"]),
        ("tau/hint", "challenge", d_sig, 16 * d_sig, d_sig),
    ]
    for (name, degree, message), gamma, terminal in zip(STAGES, gammas, terminals):
        out.append((f"{name}/gamma", "challenge", gamma, 16 * gamma, gamma))
        for index in range(rounds):
            out.append((f"{name}/round/{index}/message", "absorb", message, 16 * message, 0))
            out.append((f"{name}/round/{index}/challenge", "challenge", 1, 16, degree))
        out.append((f"{name}/terminal", "absorb", terminal, 16 * terminal, 0))
    out.append(("pcs/session", "export", 1, 32, 0))
    return out


def work_plan(parameter_set, padded):
    """Work bits of the protected sites, in transcript order."""
    return [work_bits(debit) for _, kind, atoms, _, debit in events(parameter_set, padded)
            if kind == "challenge" and atoms and work_bits(debit)]


def nonce_bytes(bits):
    """(worst, expected) canonical LEB128 bytes of one nonce. The honest
    prover searches upward from zero, so the nonce is geometric."""
    worst = math.ceil((bits + NONCE_SLACK_BITS) / 7)
    miss = 1 - 2.0 ** -bits
    expected = 1 + sum(miss ** (1 << (7 * i)) for i in range(1, worst))
    return worst, expected


def unground_numerator(parameter_set, padded):
    """Interactive Schwartz-Zippel numerator over |K|: two zero-check points
    of R variables, one of d_sig, four batching draws (psi and three
    gammas), and rounds of degree 3 + 5 + 3."""
    d_sig = padded.bit_length() - 1
    rounds = COEFFICIENT_VARS + d_sig
    return 2 * rounds + d_sig + 4 + 11 * rounds


def piop_rows():
    rows = []
    for parameter_set in SETS:
        for padded in padded_counts():
            plan = events(parameter_set, padded)
            by_site = {site: work_bits(debit) for site, kind, atoms, _, debit in plan
                       if kind == "challenge" and atoms}
            bits = work_plan(parameter_set, padded)
            rounds = COEFFICIENT_VARS + padded.bit_length() - 1
            rows.append({
                "set": parameter_set,
                "padded": padded,
                "rounds": rounds,
                "tau": by_site["tau/range"],
                "psi": by_site["psi"],
                "hint": by_site.get("tau/hint", 0),
                "gamma": [by_site[f"{name}/gamma"] for name, _, _ in STAGES],
                "round": [by_site[f"{name}/round/0/challenge"] for name, _, _ in STAGES],
                "sites": len(bits),
                "worst_bytes": sum(nonce_bytes(b)[0] for b in bits),
                "expected_bytes": sum(nonce_bytes(b)[1] for b in bits),
                "expected_hashes": sum(2**b for b in bits),
                "unground": unground_numerator(parameter_set, padded),
            })
    return rows


def check_piop():
    print("ML-DSA PIOP work plan")
    audit.require("field is the exact Falcon challenge field",
                  K_FIELD == (2**64 - 59) ** 2 and K_FIELD < 2**128)
    audit.require("table counts match mldsa.md Section 3",
                  source_count(44) == 114 and source_count(65) == 166)
    for debit, bits in ((1, 1), (3, 2), (4, 3), (5, 3), (8, 4), (16, 5), (114, 7),
                        (124, 7), (166, 8), (179, 8), (228, 8), (332, 9)):
        audit.require(f"work bits of debit {debit}", work_bits(debit) == bits,
                      f"g = {work_bits(debit)}")
    for row in piop_rows():
        label = f"ML-DSA-{row['set']} N*={row['padded']}"
        plan = events(row["set"], row["padded"])
        sites = [site for site, *_ in plan]
        audit.require(f"{label} sites are distinct", len(sites) == len(set(sites)))
        audit.require(f"{label} event count",
                      len(plan) == 6 + 3 * (2 + 2 * row["rounds"]) + 1, str(len(plan)))
        covered = all(
            Fraction(2**128 * debit, K_FIELD) <= 2 ** work_bits(debit)
            and (work_bits(debit) == 0
                 or Fraction(2**128 * debit, K_FIELD) > 2 ** (work_bits(debit) - 1))
            for _, kind, atoms, _, debit in plan if kind == "challenge" and atoms)
        audit.require(f"{label} every field site is ground to 2^-128, minimally", covered,
                      f"{row['sites']} sites")
        audit.require(f"{label} nonce width fits the native u32",
                      max(work_plan(row["set"], row["padded"])) + NONCE_SLACK_BITS <= 32)
        audit.require(f"{label} unground numerator stays below 2^8",
                      row["unground"] < 256, str(row["unground"]))


def load_report():
    with open(REPORT, encoding="utf-8") as handle:
        return json.load(handle, parse_int=int)


def pcs_rows(report):
    """Validate the audit and return one summary row per catalog row."""
    print("\nML-DSA PCS catalog audit")
    audit.require("native audit schema is current",
                  report.get("schema") == audit.EXPECTED_SCHEMA, str(report.get("schema")))
    audit.require("audit provenance is the pinned Akita revision",
                  report.get("akita_revision") == audit.EXPECTED_AKITA,
                  str(report.get("akita_revision")))
    families = report.get("families")
    audit.require("the audit holds the ML-DSA family alone",
                  isinstance(families, list) and len(families) == 1
                  and families[0].get("name") == FAMILY)
    if not (isinstance(families, list) and len(families) == 1):
        return []
    rows = families[0].get("rows", [])
    expected_keys = {(nv, source_count(s)) for nv in PCS_NUM_VARS for s in SETS}
    keys = [(row["key"]["final_group"]["num_vars"],
             row["key"]["final_group"]["num_polynomials"]) for row in rows]
    audit.require("rows are exactly the single-group rows of both sets",
                  len(keys) == len(expected_keys) and set(keys) == expected_keys,
                  f"{len(keys)} rows")
    summaries = []
    for row, (num_vars, polynomials) in zip(rows, keys):
        label = f"{FAMILY} ({num_vars}, {polynomials})"
        audit.require(f"{label} has key, profiles, groups, exact schedule and audit",
                      all(field in row for field in
                          ("key", "profiles", "group_profiles", "fold_count",
                           "planner_estimate", "sis_occurrences", "schedule_json")))
        schedule = audit.schedule_from_row(row)
        profiles = audit.profiles_from_row(row)
        audit.require(f"{label} is one group with no precommitted group and no setup prefix",
                      row["key"]["precommitteds"] == []
                      and row["key"]["root_accumulated_setup_prefix_len"] == 0
                      and profiles["precommitteds"] == []
                      and len(schedule["root"]["params"]["groups"]["entries"]) == 1)
        folds = len(schedule["recursive_folds"]) + 2
        audit.require(f"{label} fold count matches schedule", row["fold_count"] == folds,
                      f"{folds} folds")
        digests = audit.table_digests(schedule)
        audit.require(f"{label} embeds current Akita SIS table identities",
                      bool(digests) and set(digests) <= audit.CURRENT_SIS_TABLE_DIGESTS,
                      f"{len(digests)} matrix table references")
        policies = set()

        def collect(value):
            if isinstance(value, dict):
                if "policy" in value:
                    policies.add(value["policy"])
                for child in value.values():
                    collect(child)
            elif isinstance(value, list):
                for child in value:
                    collect(child)

        collect(schedule)
        audit.require(f"{label} every SIS table reference uses the production policy",
                      policies == {"Quantum169BitADPS16"}, ", ".join(sorted(policies)))
        cwss = audit.conditional_cwss_terms(schedule)
        expected_terms = sum(
            len(fold["params"]["groups"]["entries"])
            for fold in [schedule["root"], *schedule["recursive_folds"]]) + 1
        audit.require(f"{label} has one CWSS term per fold group plus terminal",
                      len(cwss) == expected_terms, f"{len(cwss)} terms")
        _, _, cwss_sum = audit.conditional_cwss_summary(schedule)
        roles = Counter()
        valid = 0
        for index, occurrence in enumerate(row["sis_occurrences"]):
            result = audit.validate_occurrence(occurrence, label, index)
            if result is not None:
                roles[result[0]] += 1
                valid += 1
        audit.require(f"{label} all SIS occurrence descriptors are valid",
                      valid == len(row["sis_occurrences"]),
                      f"{valid}/{len(row['sis_occurrences'])} valid")
        estimate = row["planner_estimate"]
        summaries.append({
            "num_vars": num_vars,
            "polynomials": polynomials,
            "payload": int(estimate["estimated_proof_payload_bytes"]),
            "setup": int(estimate["estimated_num_setup_field_elements"]),
            "folds": folds,
            "occurrences": len(row["sis_occurrences"]),
            "roles": roles,
            "cwss_log2": math.log2(cwss_sum),
        })
    return summaries


def render_tables(pcs):
    lines = [
        "| Set | $`N^*`$ | Rounds | tau (range, ring) | psi | tau hint | gamma (S1, S2, S3) |"
        " round (S1, S2, S3) | Protected sites | Nonce bytes, worst | Nonce bytes, expected |"
        " Expected work hashes | Unground numerator |",
        "| --- | ---: | ---: | ---: | ---: | ---: | --- | --- | ---: | ---: | ---: | ---: | ---: |",
    ]
    for row in piop_rows():
        lines.append(
            f"| ML-DSA-{row['set']} | {row['padded']} | {row['rounds']} | {row['tau']} |"
            f" {row['psi']} | {row['hint']} | {', '.join(map(str, row['gamma']))} |"
            f" {', '.join(map(str, row['round']))} | {row['sites']} | {row['worst_bytes']} |"
            f" {row['expected_bytes']:.1f} | {row['expected_hashes']:,} | {row['unground']} |")
    lines += [
        "",
        "| Catalog row (variables, tables) | Payload estimate | Setup field elements |"
        " Fold levels | SIS occurrences: Inner; Outer; Open; Compression |"
        " $`\\log_2`$ of the conditional CWSS sum |",
        "| --- | ---: | ---: | ---: | --- | ---: |",
    ]
    for row in sorted(pcs, key=lambda r: (r["polynomials"], r["num_vars"])):
        roles = row["roles"]
        lines.append(
            f"| ({row['num_vars']}, {row['polynomials']}) | {row['payload']:,} B |"
            f" {row['setup']:,} | {row['folds']} | {row['occurrences']}:"
            f" {roles['Inner']}; {roles['Outer']}; {roles['Open']}; {roles['Compression']} |"
            f" {row['cwss_log2']:.2f} |")
    return "\n".join(lines)


def check_document(rendered):
    try:
        text = LEDGER.read_text(encoding="utf-8")
    except OSError as error:
        audit.require("ledger document is readable", False, str(error))
        return
    present = BEGIN in text and END in text
    audit.require("ledger document carries the generated tables", present)
    if present:
        body = text.split(BEGIN, 1)[1].split(END, 1)[0].strip()
        audit.require("ledger tables are current", body == rendered.strip())


def main():
    arguments = sys.argv[1:]
    if arguments == ["--work-plan"]:
        for parameter_set in SETS:
            for padded in padded_counts():
                bits = " ".join(map(str, work_plan(parameter_set, padded)))
                print(f"{parameter_set} {padded} {bits}")
        return 0
    if arguments not in ([], ["--check"], ["--tables"]):
        print(__doc__)
        return 2
    quiet = arguments == ["--tables"]
    audit.QUIET = quiet
    audit.FAILURES.clear()
    if quiet:
        print(render_tables(pcs_rows_quiet()))
        return 0
    check_piop()
    pcs = pcs_rows(load_report())
    rendered = render_tables(pcs)
    if arguments == ["--check"]:
        check_document(rendered)
    if audit.FAILURES:
        print(f"\nFAILED: {len(audit.FAILURES)} check(s)")
        for failure in audit.FAILURES:
            print(f"  {failure}")
        return 1
    print("\nAll ML-DSA ledger checks passed.")
    return 0


def pcs_rows_quiet():
    import contextlib
    import io
    with contextlib.redirect_stdout(io.StringIO()):
        return pcs_rows(load_report())


if __name__ == "__main__":
    sys.exit(main())
