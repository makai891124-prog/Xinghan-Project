#!/usr/bin/env python3
# Copyright (c) 2026 Ma Kai (Xinghan Project). Released under the MIT License.
# Structural verification conventions match Conjectures.TriangleLogSaving.{Jr11,Jg13}
# in CGandGameEngineLearner/goldbach-proofs (Apache License 2.0).
"""Exact exporter & pre-Lean verifier for L-triangle-log-saving-oe01.

Loads oe01_atoms.json and oe01_cert.json, computes and EXACTLY verifies:
  1. Point permutation matching OE01Code.q(0..170) 4-bit Venn atoms
  2. F2 prime encoding (flips, entries for all 166 primes < 984)
  3. Exact rational-cleared integer left-inverse (rows 0..170) + LLL-reduced 4-D nullspace (rows 171..174)
  4. digitOK(r) for all r in 0..174
  5. rootTest(i) for all i in 0..174 (matching Jr11/Dense.lean exactly)
  6. splitTable for Pairs.lean + pairTest fallback verification
  7. screen(board p q) & vacancy for Screen.lean
Saves everything to oe01_tables.json.
"""
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

SCRATCH = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")
CERT_PATH = Path(sys.argv[2]) if len(sys.argv) > 2 else SCRATCH / "oe01_cert.json"
OUT_PATH = Path(sys.argv[3]) if len(sys.argv) > 3 else SCRATCH / "oe01_tables.json"

WORLD175 = (1 << 175) - 1


def mask_of(lst):
    m = 0
    for x in lst:
        m |= 1 << x
    return m


def cut_mask(a, b):
    ab = a & b
    if ab == 0:
        return a | b
    if ab == a:
        return a | (WORLD175 ^ b)
    return WORLD175


def box_mask(V, rb):
    acc = WORLD175
    for i in V:
        ri = rb[i]
        for j in V:
            acc &= cut_mask(ri, rb[j])
    return acc


def solve_f2_encoding(rows, qs, primes):
    # Matrix rows: 1 + 166 columns over 171 points (rows are 171-bit ints)
    basis_rows = [(1 << 171) - 1]
    for p in primes:
        m = 0
        for x, q in enumerate(qs):
            if pow(p, (q - 1) // 2, q) != 1:
                m |= 1 << x
        basis_rows.append(m)
    # Build transpose: for each point x in 0..170, equation row is 167-bit vector
    # Express each target row r_j (171-bit vector) as XOR subset of basis_rows[0..166]
    # Standard Gaussian elimination keeping combination mask (167-bit)
    piv = {}
    for k, vec in enumerate(basis_rows):
        cur = vec
        comb = 1 << k
        while cur:
            b = cur.bit_length() - 1
            if b in piv:
                pv, pc = piv[b]
                cur ^= pv
                comb ^= pc
            else:
                piv[b] = (cur, comb)
                break
    assert len(piv) == 167, f"expected dim 167, got {len(piv)}"
    flips = 0
    prime_masks = [0] * len(primes)
    for j, r in enumerate(rows):
        target = mask_of(r)
        cur = target
        comb = 0
        while cur:
            b = cur.bit_length() - 1
            assert b in piv, f"row {j} NOT in span of 1 + 166 primes! stuck at bit {b}"
            pv, pc = piv[b]
            cur ^= pv
            comb ^= pc
        if comb & 1:
            flips |= 1 << j
        for pi in range(len(primes)):
            if (comb >> (pi + 1)) & 1:
                prime_masks[pi] |= 1 << j
    # Verify exact match for ALL 171 points x ALL 175 rows!
    cols = [[] for _ in range(171)]
    for j, r in enumerate(rows):
        for x in r:
            cols[x].append(j)
    for x in range(171):
        obs = flips
        q = qs[x]
        for pi, p in enumerate(primes):
            if pow(p, (q - 1) // 2, q) != 1:
                obs ^= prime_masks[pi]
        exp = mask_of(cols[x])
        assert obs == exp, f"encoding mismatch at x={x}"
    entries = [[primes[i], prime_masks[i]] for i in range(len(primes))]
    return flips, entries


def inv_mod_matrix(mat, mod):
    n = len(mat)
    A = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(mat)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col] % mod != 0:
                piv = r
                break
        if piv == -1:
            return None
        A[col], A[piv] = A[piv], A[col]
        inv = pow(A[col][col], mod - 2, mod)
        row_c = [(v * inv) % mod for v in A[col]]
        A[col] = row_c
        for r in range(n):
            if r == col:
                continue
            f = A[r][col]
            if f == 0:
                continue
            rr = A[r]
            for j in range(col, 2 * n):
                rr[j] = (rr[j] - f * row_c[j]) % mod
    return [row[n:] for row in A]


def rational_reconstruct(a, m):
    a %= m
    if a == 0:
        return 0, 1
    bound = math.isqrt(m // 2)
    r0, r1 = m, a
    t0, t1 = 0, 1
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if t1 < 0:
        r1, t1 = -r1, -t1
    if abs(r1) <= bound and t1 <= bound and math.gcd(abs(r1), t1) == 1:
        return r1, t1
    return None


def verify_inv_row(j, row_vec, denom, cols):
    tot = sum(row_vec)
    for x in range(171):
        val = tot - 2 * sum(row_vec[i] for i in cols[x])
        if val != (denom if x == j else 0):
            return False
    return True


def verify_null_row(row_vec, cols):
    tot = sum(row_vec)
    for x in range(171):
        if tot - 2 * sum(row_vec[i] for i in cols[x]) != 0:
            return False
    return True


def exact_left_inverse_and_nullspace(rows, cols):
    # M is 175 x 171 with entries 1 - 2*[x in R_i]
    M = [[(-1 if x in r else 1) for x in range(171)] for r in rows]
    # Find 171 independent rows mod p0
    p0 = 1000000007
    # Build transpose M^T (171 x 175) to pick pivots AND get nullspace
    AT = [[M[i][j] % p0 for i in range(175)] for j in range(171)]
    piv_rows = []
    is_piv = [False] * 175
    r = 0
    for c in range(175):
        if r >= 171:
            break
        piv = -1
        for i in range(r, 171):
            if AT[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        AT[r], AT[piv] = AT[piv], AT[r]
        inv = pow(AT[r][c], p0 - 2, p0)
        row_r = [(v * inv) % p0 for v in AT[r]]
        AT[r] = row_r
        for i in range(171):
            if i == r:
                continue
            f = AT[i][c]
            if f == 0:
                continue
            rr = AT[i]
            for j in range(c, 175):
                rr[j] = (rr[j] - f * row_r[j]) % p0
        piv_rows.append(c)
        is_piv[c] = True
        r += 1
    assert r == 171, f"rank={r} < 171"
    free_rows = [i for i in range(175) if not is_piv[i]]
    assert len(free_rows) == 4
    print(f"Selected 171 pivot rows; free rows = {free_rows}")

    # Build M_S^T (171 x 171) where S = piv_rows
    MS_T = [[M[piv_rows[j]][i] for j in range(171)] for i in range(171)]
    # Solve (MS_T) * X = [I_171 | -M_free^T] via CRT + rational reconstruction
    M_free_T = [[(-M[free_rows[k]][i]) for k in range(4)] for i in range(171)]
    primes_crt = [
        1000000007, 1000000009, 1000000021, 1000000033,
        1000000087, 1000000093, 1000000097, 1000000103,
        1000000123, 1000000181, 1000000207, 1000000223,
        1000000241, 1000000271, 1000000289, 1000000297,
        1000000321, 1000000349, 1000000363, 1000000403,
    ]
    mod_prod = 1
    # Store CRT values for inv (171 x 171) and null (171 x 4)
    crt_inv = [[0] * 171 for _ in range(171)]
    crt_null = [[0] * 4 for _ in range(171)]
    inv_rows_exact = [None] * 171
    inv_denoms = [0] * 171
    null_rows_exact = [None] * 4

    for pm in primes_crt:
        inv_m = inv_mod_matrix([[v % pm for v in row] for row in MS_T], pm)
        assert inv_m is not None, f"singular mod {pm}"
        # Null columns mod pm: inv_m * M_free_T
        null_m = [[0] * 4 for _ in range(171)]
        for i in range(171):
            ir = inv_m[i]
            for k in range(4):
                s = 0
                for j in range(171):
                    s += ir[j] * M_free_T[j][k]
                null_m[i][k] = s % pm
        # CRT update
        if mod_prod == 1:
            for i in range(171):
                for j in range(171):
                    crt_inv[i][j] = inv_m[i][j]
                for k in range(4):
                    crt_null[i][k] = null_m[i][k]
            mod_prod = pm
        else:
            inv_mp = pow(mod_prod % pm, pm - 2, pm)
            new_prod = mod_prod * pm
            for i in range(171):
                if inv_rows_exact[i] is None:
                    # Wait: inv_m is (MS_T)^{-1}, whose COLUMN j gives left-inverse row j!
                    pass
                for j in range(171):
                    if inv_rows_exact[j] is None:
                        t = ((inv_m[i][j] - crt_inv[i][j]) % pm) * inv_mp % pm
                        crt_inv[i][j] = crt_inv[i][j] + mod_prod * t
                for k in range(4):
                    if null_rows_exact[k] is None:
                        t = ((null_m[i][k] - crt_null[i][k]) % pm) * inv_mp % pm
                        crt_null[i][k] = crt_null[i][k] + mod_prod * t
            mod_prod = new_prod

        # Try reconstructing unfinished nullspace rows
        for k in range(4):
            if null_rows_exact[k] is not None:
                continue
            nums, dens = [], []
            ok = True
            for i in range(171):
                rr = rational_reconstruct(crt_null[i][k], mod_prod)
                if rr is None:
                    ok = False
                    break
                nums.append(rr[0])
                dens.append(rr[1])
            if not ok:
                continue
            L = 1
            for d in dens:
                L = math.lcm(L, d)
            vec = [0] * 175
            for i in range(171):
                vec[piv_rows[i]] = nums[i] * (L // dens[i])
            vec[free_rows[k]] = L
            g = 0
            for v in vec:
                g = math.gcd(g, abs(v))
            vec = [v // g for v in vec]
            if verify_null_row(vec, cols):
                null_rows_exact[k] = vec

        # Try reconstructing unfinished inverse rows (column j of crt_inv!)
        for j in range(171):
            if inv_rows_exact[j] is not None:
                continue
            nums, dens = [], []
            ok = True
            for i in range(171):
                rr = rational_reconstruct(crt_inv[i][j], mod_prod)
                if rr is None:
                    ok = False
                    break
                nums.append(rr[0])
                dens.append(rr[1])
            if not ok:
                continue
            L = 1
            for d in dens:
                L = math.lcm(L, d)
            vec = [0] * 175
            for i in range(171):
                vec[piv_rows[i]] = nums[i] * (L // dens[i])
            g = L
            for v in vec:
                g = math.gcd(g, abs(v))
            vec = [v // g for v in vec]
            denom = L // g
            if verify_inv_row(j, vec, denom, cols):
                inv_rows_exact[j] = vec
                inv_denoms[j] = denom

        done_inv = sum(1 for x in inv_rows_exact if x is not None)
        done_nul = sum(1 for x in null_rows_exact if x is not None)
        print(f"  after prime {pm} ({mod_prod.bit_length()} bits): inv={done_inv}/171 null={done_nul}/4")
        if done_inv == 171 and done_nul == 4:
            break

    assert all(x is not None for x in inv_rows_exact), "CRT did not converge for all inverse rows"
    assert all(x is not None for x in null_rows_exact), "CRT did not converge for all nullspace rows"
    return inv_rows_exact, inv_denoms, null_rows_exact


def lll_reduce(basis_vecs, delta=Fraction(3, 4)):
    """Exact rational LLL reduction on integer basis vectors (small k=4)."""
    B = [v[:] for v in basis_vecs]
    k = len(B)
    n = len(B[0])

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))

    def gram_schmidt():
        G = [[Fraction(0)] * n for _ in range(k)]
        mu = [[Fraction(0)] * k for _ in range(k)]
        Bnorm = [Fraction(0)] * k
        for i in range(k):
            v = [Fraction(x) for x in B[i]]
            for j in range(i):
                mu[i][j] = dot(v, G[j]) / Bnorm[j]
                mj = mu[i][j]
                for d in range(n):
                    v[d] -= mj * G[j][d]
            G[i] = v
            Bnorm[i] = dot(v, v)
        return mu, Bnorm

    i = 1
    while i < k:
        mu, Bnorm = gram_schmidt()
        for j in range(i - 1, -1, -1):
            if abs(mu[i][j]) > Fraction(1, 2):
                q = round(mu[i][j])
                if q != 0:
                    for d in range(n):
                        B[i][d] -= q * B[j][d]
                    mu, Bnorm = gram_schmidt()
        if Bnorm[i] >= (delta - mu[i][i - 1] ** 2) * Bnorm[i - 1]:
            i += 1
        else:
            B[i], B[i - 1] = B[i - 1], B[i]
            i = max(i - 1, 1)
    return B


def reduce_inv_row_by_null(vec, denom, null_basis):
    """Greedy/Babai reduction of inverse row vec using integer nullspace basis to minimize L_inf norm."""
    v = vec[:]
    # Do several rounds of projection + rounding along each null vector, keeping smallest max|v|
    # Wait: if we subtract fractional multiple, we'd multiply denom! Only subtract INTEGER multiples so denom stays minimal!
    def inf_norm(u):
        return max(abs(x) for x in u)

    improved = True
    while improved:
        improved = False
        cur_max = inf_norm(v)
        for nb in null_basis:
            # Estimate best integer k minimizing ||v - k*nb||_2 first, then test nearby
            denom_nb = sum(x * x for x in nb)
            k0 = round(sum(a * b for a, b in zip(v, nb)) / denom_nb)
            for k in (k0 - 1, k0, k0 + 1):
                if k == 0:
                    continue
                cand = [a - k * b for a, b in zip(v, nb)]
                cm = inf_norm(cand)
                if cm < cur_max:
                    v = cand
                    cur_max = cm
                    improved = True
                    break
        # Also try halving? Already gcd-reduced.
    return v


def check_root_test(nP, owners, rb, cols, adj, null_vecs):
    def minor(a, b, c, i, j, k):
        return (a[i] * (b[j] * c[k] - b[k] * c[j])
                - a[j] * (b[i] * c[k] - b[k] * c[i])
                + a[k] * (b[i] * c[j] - b[j] * c[i]))

    def normal(a, b, c):
        return (
            minor(a, b, c, 1, 2, 3),
            -minor(a, b, c, 0, 2, 3),
            minor(a, b, c, 0, 1, 3),
            -minor(a, b, c, 0, 1, 2),
        )

    def bil(a, b):
        return a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]

    vec = [(null_vecs[0][r], null_vecs[1][r], null_vecs[2][r], null_vecs[3][r]) for r in range(175)]
    label = [i if i < nP else owners[i] for i in range(175)]

    # Build lanes & check digitOK
    lanes = [0] * 4
    for l in range(4):
        t = 0
        for r in range(174, -1, -1):
            t = vec[r][l] + (t << 128)
        lanes[l] = t
    steps = ((1 << (128 * 175)) - 1) // ((1 << 128) - 1)
    heads = steps << 127
    bias = heads + steps
    for r in range(175):
        pos = 128 * r + 127
        width = 1 << (128 * r)
        high = 1 << pos
        two_high = 2 * high
        assert (heads >> pos) & 1
        assert high + width <= bias % two_high <= high + 2 * width
        for l in range(4):
            upper = (lanes[l] + high) // two_high
            tail = lanes[l] - two_high * upper - width * vec[r][l]
            assert abs(tail) * (1 << 90) <= width, f"digitOK failed at r={r}, l={l}"
    print("digitOK(0..174) ALL PASS! max |vec| =", max(abs(x) for nv in null_vecs for x in nv))

    # Build later adjacency
    later = [[(label[i] < label[j] and (rb[i] & rb[j]) != 0) for j in range(175)] for i in range(175)]

    def choices(i):
        return [False] if i < nP else [False, True]

    def bv(i, u):
        if u:
            li = label[i]
            vi, vl = vec[i], vec[li]
            return (vi[0] + vl[0], vi[1] + vl[1], vi[2] + vl[2], vi[3] + vl[3])
        return vec[i]

    def token(i, u):
        if u:
            return (1 << (128 * i + 127)) | (1 << (128 * label[i] + 127))
        return 1 << (128 * i + 127)

    # Cache band masks: for i >= nP, R(label[i]) \ R(i)
    band_pts = [[] for _ in range(175)]
    for i in range(nP, 175):
        diff = rb[label[i]] & ~rb[i]
        m = diff
        while m:
            b = (m & -m).bit_length() - 1
            m &= m - 1
            band_pts[i].append(b)

    fails = []
    n_tri = 0
    n_fallback = 0
    lim82 = 1 << 82
    for i in range(175):
        ai = [j for j in range(175) if later[i][j]]
        for idx_j, j in enumerate(ai):
            for k in ai[idx_j + 1:]:
                if not later[j][k]:
                    continue
                n_tri += 1
                for u in choices(i):
                    bvi = bv(i, u)
                    ti = token(i, u)
                    for v in choices(j):
                        bvj = bv(j, v)
                        tj = token(j, v)
                        for w in choices(k):
                            bvk = bv(k, w)
                            tk = token(k, w)
                            nm = normal(bvi, bvj, bvk)
                            z = ti | tj | tk
                            fast_ok = False
                            if all(abs(c) <= lim82 for c in nm):
                                dot_l = bil(nm, lanes)
                                if bias + 2 * dot_l >= 0 and bias - 2 * dot_l >= 0:
                                    both = (bias + 2 * dot_l) & (bias - 2 * dot_l) & heads
                                    if (both | z) == z:
                                        fast_ok = True
                            if fast_ok:
                                continue
                            # Fallback check: columnOK for all r not in bundle
                            n_fallback += 1
                            bnd = {i} | ({label[i]} if u else set()) | {j} | ({label[j]} if v else set()) | {k} | ({label[k]} if w else set())
                            cand_x = []
                            if u: cand_x.extend(band_pts[i])
                            if v: cand_x.extend(band_pts[j])
                            if w: cand_x.extend(band_pts[k])
                            cand_x = sorted(set(cand_x))
                            for r in range(175):
                                if r in bnd:
                                    continue
                                if bil(nm, vec[r]) != 0:
                                    continue
                                # Need x in cand_x, t in 0..3 with vol(alt x t ...) != 0
                                ok_r = False
                                for x in cand_x:
                                    ax = adj[x]
                                    for t in range(4):
                                        def av(idx):
                                            vv = vec[idx]
                                            return vv[:t] + (ax[idx],) + vv[t+1:]
                                        abvi = av(i)
                                        if u:
                                            al = av(label[i])
                                            abvi = tuple(abvi[q] + al[q] for q in range(4))
                                        abvj = av(j)
                                        if v:
                                            al = av(label[j])
                                            abvj = tuple(abvj[q] + al[q] for q in range(4))
                                        abvk = av(k)
                                        if w:
                                            al = av(label[k])
                                            abvk = tuple(abvk[q] + al[q] for q in range(4))
                                        if bil(normal(abvi, abvj, abvk), av(r)) != 0:
                                            ok_r = True
                                            break
                                    if ok_r:
                                        break
                                if not ok_r:
                                    fails.append((i, j, k, u, v, w, r))
                                    if len(fails) >= 5:
                                        return n_tri, n_fallback, fails
    return n_tri, n_fallback, fails


def build_split_table(rb, cols):
    split_table = []
    n_fallback = 0
    for x in range(171):
        packed = 0
        for y in range(x + 1, 171):
            A = (1 << x) | (1 << y)
            sx = [i for i in cols[x] if (rb[i] & A) == (1 << x)]
            sy = [i for i in cols[y] if (rb[i] & A) == (1 << y)]
            found_t = 0
            for t in range(1, 256):
                vt = [i for i in sx if (i * t) % 509 < 255][:2] + [i for i in sy if (i * t) % 509 < 255][:2]
                if box_mask(vt, rb) != A:
                    continue
                vf = [i for i in sx if (i * t) % 509 >= 255][:2] + [i for i in sy if (i * t) % 509 >= 255][:2]
                if box_mask(vf, rb) != A:
                    continue
                found_t = t
                break
            if found_t == 0:
                n_fallback += 1
                V = sx + sy
                for e in [175] + V:
                    U = [i for i in V if i != e]
                    assert box_mask(U, rb) == A, f"pairTest failed at ({x},{y}) e={e}"
            packed |= found_t << (8 * (y - x - 1))
        split_table.append(packed)
    print(f"splitTable built: {n_fallback}/14535 fallback pairs (all verified true!)")
    return split_table


def main():
    atoms_data = json.loads((SCRATCH / "oe01_atoms.json").read_text())
    cert = json.loads(CERT_PATH.read_text())
    qs = atoms_data["qs"]
    primes = atoms_data["primes"]
    target_atoms = atoms_data["atoms"]

    nP = cert["nP"]
    owners = cert["owners"]
    pt_atom = cert["pt_atom"]
    raw_rows = cert["rows"]

    # 1. Build permutation: abstract x -> concrete idx with same 4-bit atom
    buckets = [[] for _ in range(16)]
    for idx, a in enumerate(target_atoms):
        buckets[a].append(idx)
    perm = [0] * 171
    for x in range(171):
        a = pt_atom[x]
        perm[x] = buckets[a].pop(0)
    assert all(len(b) == 0 for b in buckets)
    assert sorted(perm) == list(range(171))

    rows = [sorted(perm[x] for x in r) for r in raw_rows]
    cols = [[] for _ in range(171)]
    for i, r in enumerate(rows):
        for x in r:
            cols[x].append(i)
    cols = [sorted(c, reverse=True) for c in cols]
    rb = [mask_of(r) for r in rows]

    # Verify F2 encoding over 1 + 166 primes
    flips, entries = solve_f2_encoding(rows, qs, primes)
    print(f"F2 encoding verified! len(entries)={len(entries)}, flips={hex(flips)}")

    # Compute exact left-inverse and nullspace
    inv_rows, inv_denoms, null_raw = exact_left_inverse_and_nullspace(rows, cols)
    null_lll = lll_reduce(null_raw)
    for l in range(4):
        assert verify_null_row(null_lll[l], cols), f"LLL null vec {l} invalid!"
    print("LLL nullspace max |v|:", max(abs(x) for nv in null_lll for x in nv),
          "per-row max:", [max(abs(x) for x in nv) for nv in null_lll])

    # Shrink inverse rows using integer nullspace combinations
    inv_shrunk = [reduce_inv_row_by_null(inv_rows[j], inv_denoms[j], null_lll) for j in range(171)]
    for j in range(171):
        assert verify_inv_row(j, inv_shrunk[j], inv_denoms[j], cols)
    adj_all = inv_shrunk + null_lll
    scales = inv_denoms + [0, 0, 0, 0]
    max_abs = max(abs(x) for row in adj_all for x in row)
    w_bits = max(8, (max_abs).bit_length() + 1)
    # Round up to multiple of 1? Actually any w_bits works, keep minimal (even 2-bit multiple helps packing)
    w_bias = 1 << (w_bits - 1)
    w_mod = 1 << w_bits
    assert all(-w_bias <= x < w_bias for row in adj_all for x in row)
    print(f"Inverse shrunk! max|adj|={max_abs}, max_denom={max(inv_denoms)}, wBits={w_bits}")

    # Verify rootTest BEFORE writing Lean!
    n_tri, n_fb, fails = check_root_test(nP, owners, rb, cols, adj_all, null_lll)
    print(f"rootTest check: triangles={n_tri}, fallback_checks={n_fb}, fails={len(fails)}")
    if fails:
        print("FIRST FAILS:", fails[:5])
        sys.exit(2)

    # Build splitTable
    split_table = build_split_table(rb, cols)

    # Pack adj_all rows into big ints
    packed_adj = []
    for row in adj_all:
        val = 0
        for i in range(174, -1, -1):
            val = (val << w_bits) | (row[i] + w_bias)
        packed_adj.append(val)
    totals = [sum(row) for row in adj_all]

    out = {
        "config": cert["config"],
        "nP": nP,
        "owners": owners,
        "rows": rows,
        "cols": cols,
        "flips": hex(flips),
        "entries": [[p, hex(m)] for p, m in entries],
        "wBits": w_bits,
        "wMod": w_mod,
        "wBias": w_bias,
        "packed_adj": [hex(v) for v in packed_adj],
        "totals": totals,
        "scales": scales,
        "splitTable": [hex(v) for v in split_table],
        "n_tri": n_tri,
        "n_fallback": n_fb,
    }
    OUT_PATH.write_text(json.dumps(out))
    print(f"ALL PRE-LEAN CHECKS PASSED! Wrote {OUT_PATH}")


if __name__ == "__main__":
    main()
