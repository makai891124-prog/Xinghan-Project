"""星汉计划 · 2026 年末归约与构造附录统一复算入口。Python 3.10+, stdlib only."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def main() -> None:
    scripts = [
        HERE / "bsd_galois_twist" / "check_d4_twist.py",
        HERE / "triangle_f2_diamonds" / "check_f2_diamonds.py",
    ]
    for script in scripts:
        print(f"=== 运行 {script.relative_to(HERE)} ===", flush=True)
        subprocess.run([sys.executable, "-B", "-X", "utf8", str(script)], check=True)
    print("全部两项 2026 年末归约与构造附录复算通过。")


if __name__ == "__main__":
    main()
