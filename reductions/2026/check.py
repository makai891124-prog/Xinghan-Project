"""星汉计划 · 2026 年末归约与构造附录统一复算入口。Python 3.10+, stdlib only."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def main() -> None:
    scripts = [
        HERE / "bsd_galois_twist" / "check_d4_twist.py",
        HERE / "triangle_f2_diamonds" / "check_f2_diamonds.py",
        HERE / "chromatic_boundary_kempe" / "check_chromatic_boundary.py",
        HERE / "chromatic_trees_higher_order_hankel" / "check_chromatic_trees_hankel.py",
        HERE / "frobenius_spectral_window" / "check_frobenius_spectrum.py",
        HERE / "gln_observation_toolkit" / "check_gln_toolkit.py",
        HERE / "hc_cocharacter_apartment" / "check_hc_apartment.py",
        HERE / "ring_threshold_zero_sum" / "check_ring_zero_sum.py",
        HERE / "gln_boundary" / "check_seam.py",
    ]
    for script in scripts:
        print(f"=== 运行 {script.relative_to(HERE)} ===", flush=True)
        subprocess.run([sys.executable, "-B", "-X", "utf8", str(script)], check=True)
    print(f"全部 {len(scripts)} 项 2026 年末归约与构造附录复算通过。")


if __name__ == "__main__":
    main()
