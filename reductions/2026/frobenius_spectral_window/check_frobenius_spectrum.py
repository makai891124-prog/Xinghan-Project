"""星汉计划 · 局部 Frobenius 谱窗口上界与二次对偶 Hilbert 偶次支配复算脚本（纯标准库）。"""
from __future__ import annotations

from fractions import Fraction
import math


def poly_mul_trunc(a: list[Fraction], b: list[Fraction], deg: int) -> list[Fraction]:
    out = [Fraction(0) for _ in range(deg + 1)]
    for i, ai in enumerate(a[: deg + 1]):
        if ai == 0:
            continue
        for j in range(min(len(b) - 1, deg - i) + 1):
            out[i + j] += ai * b[j]
    return out


def poly_inv_trunc(a: list[Fraction], deg: int) -> list[Fraction]:
    assert a[0] != 0
    inv = [Fraction(0) for _ in range(deg + 1)]
    inv[0] = Fraction(1) / a[0]
    for n in range(1, deg + 1):
        s = Fraction(0)
        for i in range(1, min(len(a) - 1, n) + 1):
            s += a[i] * inv[n - i]
        inv[n] = -s / a[0]
    return inv


def poly_pow_trunc(base: list[Fraction], exp: int, deg: int) -> list[Fraction]:
    res = [Fraction(1)] + [Fraction(0) for _ in range(deg)]
    cur = base[: deg + 1]
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_trunc(res, cur, deg)
        e >>= 1
        if e:
            cur = poly_mul_trunc(cur, cur, deg)
    return res


def check_weil_deligne_blocks() -> int:
    checked = 0
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    for q in primes:
        sqrt_q = math.sqrt(q)
        # Unitary self-dual blocks allowing internal weight shift <= 1 (i.e. block sizes m = 1, 2)
        for m in (1, 2):
            for j in range(m):
                exp_2 = 2 * j - (m - 1)
                dual_exp_2 = 2 * (m - 1 - j) - (m - 1)
                assert exp_2 + dual_exp_2 == 0, "Extremal weight exponents must cancel!"
                lam_norm_sq = Fraction(q) ** exp_2 if exp_2 >= 0 else Fraction(1) / (Fraction(q) ** (-exp_2))
                assert lam_norm_sq <= Fraction(q), f"Self-dual unitary block m={m} violated |lambda|^2 <= q"
                lam_norm = math.sqrt(float(lam_norm_sq))
                assert lam_norm <= sqrt_q + 1e-12
                if m == 1:
                    assert abs(lam_norm - 1.0) < 1e-12 and lam_norm < sqrt_q
                checked += 1
    return checked


def build_euler_series(l_seq: list[int], t_val: int, deg: int) -> list[Fraction]:
    acc = [Fraction(1)] + [Fraction(0) for _ in range(deg)]
    for d in range(1, min(len(l_seq) - 1, deg) + 1):
        ld = l_seq[d]
        if ld == 0:
            continue
        y_coeff = Fraction(t_val ** (d - 1))
        if d % 2 == 1:
            # (1 - y_coeff * X^d)^(-ld)
            denom = [Fraction(0) for _ in range(deg + 1)]
            denom[0] = Fraction(1)
            denom[d] = -y_coeff
            inv_denom = poly_inv_trunc(denom, deg)
            factor = poly_pow_trunc(inv_denom, ld, deg)
        else:
            # (1 + y_coeff * X^d)^(+ld)
            binom = [Fraction(0) for _ in range(deg + 1)]
            binom[0] = Fraction(1)
            binom[d] = y_coeff
            factor = poly_pow_trunc(binom, ld, deg)
        acc = poly_mul_trunc(acc, factor, deg)
    return acc


def check_koszul_hilbert_identities() -> None:
    deg = 14
    # Family 1: k-ray coordinate cone in K^k (h_0 = 1, h_m = k for m >= 1)
    # Super-Lie dimensions l_d for T(K^k) / <e_1^2, ..., e_k^2>
    for k in (2, 3, 4, 5):
        h = [Fraction(1)] + [Fraction(k) for _ in range(deg)]
        J = [((-1) ** j) * h[j] for j in range(deg + 1)]
        H = h[:]
        S = [h[j // 2] if j % 2 == 0 else Fraction(0) for j in range(deg + 1)]
        A = poly_inv_trunc(J, deg)

        prod_AJ = poly_mul_trunc(A, J, deg)
        assert prod_AJ == [Fraction(1)] + [Fraction(0) for _ in range(deg)]

        # Recover super-Lie ranks l_1..l_deg uniquely from G(-1) = H
        l_seq = [0 for _ in range(deg + 1)]
        for n in range(1, deg + 1):
            partial = build_euler_series(l_seq, -1, n)
            diff = H[n] - partial[n]
            # At d = n: if n is odd, y = X^n contributes +l_n; if n is even, y = -X^n contributes -l_n
            l_n = int(diff) if n % 2 == 1 else int(-diff)
            assert l_n >= 0, f"k={k}, n={n}: negative super-Lie rank {l_n}"
            l_seq[n] = l_n

        G_minus = build_euler_series(l_seq, -1, deg)
        G_plus = build_euler_series(l_seq, +1, deg)
        assert G_minus == H, f"k={k}: G(-1) != H"
        assert poly_mul_trunc(G_plus, J, deg) == S, f"k={k}: G(1) * J != S"
        assert poly_mul_trunc(S, A, deg) == G_plus, f"k={k}: S * A != G(1)"
        for n in range(deg + 1):
            assert A[n] >= 0 and A[n] <= G_plus[n], f"k={k}, n={n}: dominance A_n <= G(1)_n failed"

    # Family 2: E8 minimal nilpotent cone prefix (h_0 = 1, h_1 = 248, h_2 = 27000)
    deg_e8 = 2
    h_e8 = [Fraction(1), Fraction(248), Fraction(27000)]
    J_e8 = [Fraction(1), Fraction(-248), Fraction(27000)]
    S_e8 = [Fraction(1), Fraction(0), Fraction(248)]
    A_e8 = poly_inv_trunc(J_e8, deg_e8)
    # l_1 = 248, l_2 = C(249, 2) - 27000 = 30876 - 27000 = 3876
    l_e8 = [0, 248, 3876]
    assert A_e8 == [Fraction(1), Fraction(248), Fraction(34504)]
    G_minus_e8 = build_euler_series(l_e8, -1, deg_e8)
    G_plus_e8 = build_euler_series(l_e8, +1, deg_e8)
    assert G_minus_e8 == h_e8
    assert poly_mul_trunc(G_plus_e8, J_e8, deg_e8) == S_e8
    for n in range(1, deg_e8 + 1):
        assert float(A_e8[n]) >= (7562.0 / 58.0) ** (n / 2.0)
        assert A_e8[n] <= G_plus_e8[n]


def main() -> None:
    blocks = check_weil_deligne_blocks()
    check_koszul_hilbert_identities()
    print(f"OK frobenius_spectral_window: {blocks} local Weil-Deligne spectral checks + Koszul/E8 Euler-Hilbert identities verified.")


if __name__ == "__main__":
    main()
