"""Offline checks. No network calls or hardware submissions. CPython 3.10+."""
from pathlib import Path
import argparse
import csv
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent

def run(*argv):
    print("checking", *argv, flush=True)
    args = [sys.executable, "-B", "-X", "utf8", *argv]
    out = subprocess.run(args, cwd=HERE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         env=dict(os.environ, PYTHONOPTIMIZE="", PYTHONUTF8="1"))
    body = out.stdout.decode("utf8", "replace")
    if out.returncode != 0:
        sys.stderr.write(body)
        raise SystemExit(out.returncode)
    return body

def compare(want_proofs):
    cmd = ["certificates.py", "all"]
    if want_proofs:
        cmd.append("--check")
    rows = run(*cmd).splitlines()
    with (HERE / "checks/witnesses.tsv").open(encoding="utf8") as f:
        target = list(csv.reader(f, delimiter="\t"))[1:]
    parsed = [row.split()[:3] for row in rows]
    if len(rows) != 76 or parsed != target:
        raise SystemExit("generated Lean text or order changed")
    print("PASS 76 Lean sources", "and kernel checks" if want_proofs else "(text only)")

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--full", action="store_true", help="also replay the search studies and pre-move tests")
    p.add_argument("--lean", action="store_true", help="check all markings, pre-move forecasts and 11 contact types after lake build")
    p.add_argument("--quantum", action="store_true", help="offline Qiskit and NumPy checks")
    p.add_argument("--disk", action="store_true", help="also rebuild DAS crossover and run solo policies (NumPy), combine with --lean for 1095 additional checks")
    args = p.parse_args()
    if sys.version_info < (3, 10):
        raise SystemExit("need Python 3.10+")
    for job in ("check_probe", "check_foam", "six", "graft", "action7", "check_moments", "future", "four_lamps", "check_belt", "check_contact", "fault", "check_span", "check_echo", "check_frames", "check_shore", "check_reach", "check_tangent", "check_residue", "check_sector", "check_flat", "check_wheel", "check_segment", "check_twig", "check_pivot", "check_wide", "check_exchange", "check_tours", "check_origin_walk", "check_latitude", "check_recall", "check_selector", "check_ribbon", "check_mirror"):
        run(job+".py")
    if args.quantum:
        for job in ("gf4_channel", "pauli_twin", "basis_action"):
            run("hardware/"+job+".py")
    if args.full:
        run("policy.py", "check", "checks")
        run("sweep.py", "--replay")
        run("directions.py", "--replay")
        run("challenge.py", "replay")
        run("rescue.py")
        run("guard.py", "replay")
        run("cut_study.py", "replay")
        run("check_pivot.py", "--full")
        run("check_wide.py", "--full")
        run("check_exchange.py", "--full")
        run("check_latitude.py", "--full")
        run("check_ribbon.py", "--full")
        run("check_mirror.py", "--full")
    print(run("check_branch.py", *(["--full"] if args.full else []), *(["--lean"] if args.lean else [])).strip().splitlines()[-1])
    print(run("check_diamond.py", *(["--full"] if args.full else []), *(["--lean"] if args.lean else [])).strip().splitlines()[-1])
    print(run("check_triple.py", *(["--full"] if args.full else []), *(["--lean"] if args.lean else [])).strip().splitlines()[-1])
    print(run("check_listen.py", *(["--full"] if args.full else []), *(["--lean"] if args.lean else [])).strip().splitlines()[-1])
    print(run("check_hear.py", *(["--full"] if args.full else []), *(["--lean"] if args.lean else [])).strip().splitlines()[-1])
    print(run("fare.py").strip().splitlines()[-1])
    print(run("check_trade.py", *(["--full"] if args.full else []), *(["--lean"] if args.lean else [])).strip().splitlines()[-1])
    print(run("check_faces.py", *(["--lean"] if args.lean else [])).strip().splitlines()[-1])
    print(run("check_floor.py", *(["--lean"] if args.lean else [])).strip().splitlines()[-1])
    print(run("check_aim.py", *(["--lean"] if args.lean else [])).strip().splitlines()[-1])
    print(run("check_mean.py", *(["--lean"] if args.lean else [])).strip().splitlines()[-1])
    print(run("check_prior.py", *(["--lean"] if args.lean else [])).strip().splitlines()[-1])
    print(run("check_census.py", *(["--lean"] if args.lean else [])).strip().splitlines()[-1])
    print(run("check_window.py", *(["--lean"] if args.lean else [])).strip().splitlines()[-1])
    print(run("check_turn.py", *(["--lean"] if args.lean else [])).strip().splitlines()[-1])
    print(run("check_ports.py", *(["--lean"] if args.lean else [])).strip().splitlines()[-1])
    report = run("contact_lean.py", *(["--lean"] if args.lean else []))
    print(report.strip().splitlines()[-1], flush=True)
    compare(args.lean)
    print(run("pivot_cert.py", *(["--lean"] if args.lean else [])).strip().splitlines()[-1])
    print(run("wide_cert.py", *(["--lean"] if args.lean else [])).strip().splitlines()[-1])
    if args.full or args.lean:
        for stage in ("guard_result", "guard_extra", "guard_atlas", "cut_certificates"):
            output = run(stage+".py", *(["--lean"] if args.lean else []))
            print(output.strip().splitlines()[-1])
    if args.disk:
        run("disk_trial.py", "replay")
        run("disk_181.py")
        output = run("disk_verify.py", *(["--lean"] if args.lean else []))
        print(output.strip().splitlines()[-1])
    print("PASS requested replay")

if __name__ == "__main__":
    main()
