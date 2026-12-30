#!/usr/bin/env python3
"""Compare plantri 5.8 -> frozen with the recorded counts. No proof depends on this."""
import argparse
import csv
import subprocess
from pathlib import Path


def run(generator, checker, k, n):
    with subprocess.Popen([generator, f"-c{k}a", n], stdout=subprocess.PIPE) as p:
        try:
            out = subprocess.run([checker], stdin=p.stdout, stdout=subprocess.PIPE)
        finally:
            p.stdout.close()
    out.check_returncode()
    if p.returncode:
        raise RuntimeError(f"plantri exited with {p.returncode}")
    words = out.stdout.decode("ascii").split()
    if len(words) != 30 or len(set(words[::2])) != 15:
        raise ValueError(words)
    return dict(zip(words[::2], words[1::2]))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("generator")
    cli.add_argument("checker")
    cli.add_argument("--connectivity", choices=["4", "5"])
    cli.add_argument("--order")
    args = cli.parse_args()
    checked = 0
    with Path(__file__).with_name("frozen.csv").open(encoding="utf8", newline="") as f:
        for row in csv.DictReader(f):
            k = row.pop("connectivity")
            n = row.pop("order")
            if (args.connectivity and k != args.connectivity) or (args.order and n != args.order):
                continue
            got = run(args.generator, args.checker, k, n)
            if got != row:
                raise ValueError((k, n, got, row))
            checked += 1
            print(f"c{k} n={n} edges={got['edges']} no_signal={got['no_signal']} missed={got['missed']}", flush=True)
    if not checked:
        cli.error("no row selected")
    print("matched rows", checked)
