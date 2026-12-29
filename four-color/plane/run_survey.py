"""Regenerate the small survey with local executables. No downloads."""
import argparse
import csv
from pathlib import Path
import subprocess as sp

HERE = Path(__file__).resolve().parent


def run(generator, survey, n):
    with sp.Popen([generator, "-c5a", str(n)], stdout=sp.PIPE) as gen:
        with gen.stdout as data:
            result = sp.run([survey, "1200000"], stdin=data, capture_output=True)
        status = gen.wait()
    if result.returncode or status:
        raise RuntimeError((n, status, result.returncode, result.stderr[-1024:]))
    if result.stderr:
        raise ValueError(result.stderr[:1024])
    row = result.stdout.decode("ascii").split()
    if len(row) != 14 or len(set(row[::2])) != 7:
        raise ValueError(row)
    return {"n": n, **dict(zip(row[::2], map(int, row[1::2])))}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("plantri", type=Path)
    p.add_argument("survey", type=Path)
    p.add_argument("--staircase", action="store_true", help="compare against staircase.csv")
    p.add_argument("--through", type=int, default=28, choices=range(12, 29))
    args = p.parse_args()
    expected = "staircase.csv" if args.staircase else "survey.csv"
    with (HERE / expected).open(encoding="ascii", newline="") as data:
        rows = [{key: int(v) for key, v in r.items()} for r in csv.DictReader(data)]
    if [r["n"] for r in rows] != list(range(12, 29)):
        raise ValueError("missing size")
    count = differences = 0
    for ref in rows:
        if ref["n"] > args.through:
            break
        current = run(args.plantri.resolve(strict=True), args.survey.resolve(strict=True), ref["n"])
        if set(current) != set(ref) or any(
            current[k] != ref[k] for k in ("graphs", "found", "small", "missing")
        ) or not current["graphs"] == current["found"] < 1200000:
            raise ValueError((current, ref))
        count += current["found"]
        differences += current != ref
        print(current, flush=True)
    print(f"checked {count} inputs, search-order differences in {differences} rows")


if __name__ == "__main__":
    main()
