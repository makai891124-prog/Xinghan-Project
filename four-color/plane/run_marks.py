"""Replay plantri 5.8 -> marks and check all per-order, degree and distance counts."""
import argparse
import csv
import subprocess
from collections import defaultdict
from pathlib import Path


def run(generator, checker, k, n):
    with subprocess.Popen([generator, f"-c{k}a", n], stdout=subprocess.PIPE) as p:
        try:
            result = subprocess.run([checker], stdin=p.stdout, stdout=subprocess.PIPE)
        finally:
            p.stdout.close()
    result.check_returncode()
    if p.returncode:
        raise RuntimeError(f"plantri exited with {p.returncode}")
    first, *rest = result.stdout.decode("ascii").splitlines()
    graphs, missed = map(int, first.split())
    rows = []
    for line in rest:
        code, *counts = map(int, line.split())
        if len(counts) != 9:
            raise ValueError(line)
        rows.append([graphs, *divmod(code, 100), *counts])
    if sum(r[6] for r in rows) != missed:
        raise ValueError("miss count")
    return rows or [[graphs, *([0] * 11)]]


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("generator")
    cli.add_argument("checker")
    cli.add_argument("--connectivity", choices=["4", "5"])
    cli.add_argument("--order")
    args = cli.parse_args()
    batches = defaultdict(list)
    with Path(__file__).with_name("marks.csv").open(encoding="utf8", newline="") as f:
        data = csv.reader(f)
        next(data)
        for k, n, *row in data:
            if (args.connectivity and k != args.connectivity) or (args.order and n != args.order):
                continue
            batches[k, n].append(list(map(int, row)))
    if not batches:
        cli.error("no row selected")
    for (k, n), rows in batches.items():
        got = run(args.generator, args.checker, k, n)
        if got != rows:
            raise ValueError((k, n, got, rows))
        print(f"c{k} n={n} graphs={rows[0][0]} pairs={sum(r[3] for r in rows)}",
              flush=True)
    print("matched batches", len(batches))
