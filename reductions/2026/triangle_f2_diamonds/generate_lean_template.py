#!/usr/bin/env python3
# Copyright (c) 2026 Ma Kai (Xinghan Project). Released under the MIT License.
# Adapts Lean proof-module layout from Conjectures.TriangleLogSaving.{Je01,Jr11,Jg13}
# in CGandGameEngineLearner/goldbach-proofs (Apache License 2.0).
"""Generate all OE01 Lean files from oe01_tables.json, adapting Jr11 architecture.

Creates:
  lean/Conjectures/TriangleLogSaving/Oe01.lean
  lean/Conjectures/TriangleLogSaving/Oe01/Rows.lean
  lean/Conjectures/TriangleLogSaving/Oe01/Pack0.lean .. Pack{K-1}.lean
  lean/Conjectures/TriangleLogSaving/Oe01/Inverse.lean
  lean/Conjectures/TriangleLogSaving/Oe01/Dense.lean
  lean/Conjectures/TriangleLogSaving/Oe01/DenseChecks.lean
  lean/Conjectures/TriangleLogSaving/Oe01/Clique.lean
  lean/Conjectures/TriangleLogSaving/Oe01/Screen.lean
  lean/Conjectures/TriangleLogSaving/Oe01/Pairs.lean
  lean/Conjectures/TriangleLogSaving/Oe01/Recovery.lean
  lean/Conjectures/TriangleLogSaving/Oe01/Transport.lean
  lean/Conjectures/TriangleLogSaving/Oe01/Coding.lean
"""
import json
import sys
from pathlib import Path

SCRATCH = Path(sys.argv[1])
REPO = Path(sys.argv[2])
TABLES = json.loads((SCRATCH / "oe01_tables.json").read_text())

BASE = REPO / "lean" / "Conjectures" / "TriangleLogSaving"
JR11 = BASE / "Jr11"
OE01 = BASE / "Oe01"
OE01.mkdir(parents=True, exist_ok=True)


def write_lf(path: Path, text: str):
    data = text.replace("\r\n", "\n").encode("utf-8")
    assert len(data) <= 131072, f"{path} exceeds 131072 bytes: {len(data)}"
    path.write_bytes(data)


def main():
    nP = TABLES["nP"]
    owners = TABLES["owners"]
    rows = TABLES["rows"]
    cols = TABLES["cols"]
    flips = TABLES["flips"]
    entries = TABLES["entries"]
    wBits = TABLES["wBits"]
    wMod = TABLES["wMod"]
    wBias = TABLES["wBias"]
    packed_adj = TABLES["packed_adj"]
    totals = TABLES["totals"]
    scales = TABLES["scales"]
    split_table = TABLES["splitTable"]

    # 1. Rows.lean
    rows_txt = (JR11 / "Rows.lean").read_text(encoding="utf-8")
    rows_txt = rows_txt.replace("JR11Frame", "OE01Frame")
    rows_txt = rows_txt.replace(
        "Adapted from Conjectures.TriangleLogSaving.Je02.Rows, goldbach-proofs,\n"
        "SHA256 60e0e6fc8b6ad2cc13c5acf4647b5ebd056046c467054ff554d4fceb6649bc7f,\n"
        "based in turn on Je01 by carl-joseph-lee. This version changes the\n"
        "geometry, uses a variable number of children per parent, and adds\n"
        "extra coordinate equations for nested pairs. All tables are new.",
        "Adapted from Conjectures.TriangleLogSaving.Jr11.Rows (cyrofan) and\n"
        "Jg13 (minervaowl7) in goldbach-proofs, based on Je01 by carl-joseph-lee.\n"
        "Color-first 16-atom design for the first 166 primes at 16814.\n"
        "All tables are new for OE01."
    )
    owners_line = f"def owners : List ℕ := [{','.join(map(str, owners))}]"
    old_owners_start = rows_txt.index("def owners : List ℕ :=")
    old_owners_end = rows_txt.index("\n", old_owners_start)
    rows_txt = rows_txt[:old_owners_start] + owners_line + rows_txt[old_owners_end:]
    rows_txt = rows_txt.replace("if i < 28 then i else (owners.getD i 0) % 28",
                                f"if i < {nP} then i else (owners.getD i 0) % {nP}")
    rows_txt = rows_txt.replace("lemma low {i : ℕ} (h : i < 28)", f"lemma low {{i : ℕ}} (h : i < {nP})")
    rows_txt = rows_txt.replace("lemma label_lt (i : ℕ) : label i < 28", f"lemma label_lt (i : ℕ) : label i < {nP}")
    rt_body = "  [\n" + ",\n".join("    [" + ",".join(map(str, r)) + "]" for r in rows) + "]"
    ct_body = "  [\n" + ",\n".join("    [" + ",".join(map(str, c)) + "]" for c in cols) + "]"
    rs = rows_txt.index("def rowTable : List (List ℕ) :=")
    ce = rows_txt.index("\n\ndef rows (i : ℕ)")
    rows_txt = (
        rows_txt[:rs]
        + "def rowTable : List (List ℕ) :=\n"
        + rt_body
        + "\n\ndef columnTable : List (List ℕ) :=\n"
        + ct_body
        + rows_txt[ce:]
    )
    write_lf(OE01 / "Rows.lean", rows_txt)

    # 2. Pack0 .. Pack{K-1}.lean (keep each file < 90,000 bytes!)
    sample_hex_len = max(len(h) for h in packed_adj) + 4
    rows_per_pack = max(1, min(44, 85000 // sample_hex_len))
    pack_chunks = []
    for start in range(0, 175, rows_per_pack):
        pack_chunks.append(packed_adj[start : start + rows_per_pack])
    num_packs = len(pack_chunks)
    for pi, chunk in enumerate(pack_chunks):
        ptxt = (
            "import Mathlib\n\n"
            "/- SPDX-License-Identifier: Apache-2.0\n"
            "Packed integer left-inverse and nullspace block for OE01. -/\n\n"
            "namespace OE01Frame\n\n"
            f"def block{pi} : List ℕ :=\n"
            "  [\n"
            + ",\n".join(f"    {h}" for h in chunk)
            + "]\n\n"
            "end OE01Frame\n"
        )
        write_lf(OE01 / f"Pack{pi}.lean", ptxt)

    # 3. Inverse.lean
    pack_imports = "\n".join(f"import Conjectures.TriangleLogSaving.Oe01.Pack{pi}" for pi in range(num_packs))
    pack_concat = " ++ ".join(f"block{pi}" for pi in range(num_packs))
    # Split checked into 10 chunks of 17..18 rows
    chk_defs = []
    chk_dispatch = []
    chk_size = 18
    idx = 0
    cid = 0
    while idx < 175:
        cnt = min(chk_size, 175 - idx)
        chk_defs.append(
            f"set_option maxHeartbeats 250000000 in\n"
            f"set_option maxRecDepth 16384 in\n"
            f"lemma checked{cid} : ∀ z : Fin {cnt}, ∀ x : Fin 171, certCol ({idx} + z.val) x := by decide +kernel\n"
        )
        if idx + cnt < 175:
            chk_dispatch.append(
                f"  by_cases h{cid} : i < {idx + cnt}\n"
                f"  · have h : ∀ x : Fin 171, certCol ({idx} + (i - {idx})) x := checked{cid} ⟨i - {idx}, by omega⟩\n"
                f"    rwa [show {idx} + (i - {idx}) = i by omega] at h"
            )
        else:
            chk_dispatch.append(
                f"  have h : ∀ x : Fin 171, certCol ({idx} + (i - {idx})) x := checked{cid} ⟨i - {idx}, by omega⟩\n"
                f"  rwa [show {idx} + (i - {idx}) = i by omega] at h"
            )
        idx += cnt
        cid += 1

    inv_txt = (
        "import Conjectures.TriangleLogSaving.Oe01.Rows\n"
        f"{pack_imports}\n\n"
        "/- SPDX-License-Identifier: Apache-2.0\n"
        "Adapted from Conjectures.TriangleLogSaving.Jr11.Inverse (cyrofan) and\n"
        "Jg13.Inv (minervaowl7) in goldbach-proofs, based on Je01 by carl-joseph-lee.\n"
        "Generalized packing width and per-row rational denominators for OE01. -/\n\n"
        "namespace OE01Frame\n"
        "open Finset\n"
        "open Puncture (I)\n\n"
        f"def packed : List ℕ := {pack_concat}\n\n"
        "def adj (j i : ℕ) : ℤ :=\n"
        f"  ((((packed.getD j 0) >>> ({wBits} * i)) % {wMod} : ℕ) : ℤ) - {wBias}\n\n"
        f"def totals : List ℤ := [{','.join(map(str, totals))}]\n"
        "def total (j : ℕ) := totals.getD j 0\n"
        f"def scales : List ℤ := [{','.join(map(str, scales))}]\n"
        "def factor (j : ℕ) := scales.getD j 0\n\n"
        "def certCol (j x : ℕ) : Prop :=\n"
        "  total j - 2 * (∑ i ∈ points x, adj j i) = if x = j then factor j else 0\n\n"
        "instance (j x : ℕ) : Decidable (certCol j x) := by unfold certCol; infer_instance\n\n"
        "set_option maxHeartbeats 250000000 in\n"
        "set_option maxRecDepth 16384 in\n"
        "lemma sums : ∀ j : Fin 175, (∑ i ∈ I, adj j i) = total j := by decide +kernel\n\n"
        "set_option maxHeartbeats 120000000 in\n"
        "set_option maxRecDepth 16384 in\n"
        "lemma factors : ∀ j : Fin 171, factor j ≠ 0 := by decide +kernel\n\n"
        + "\n".join(chk_defs)
        + "\nlemma checked {i : ℕ} (hi : i < 175) : ∀ x : Fin 171, certCol i x := by\n"
        + "\n".join(chk_dispatch)
        + "\n\n"
        "lemma column {j x : ℕ} (hj : j ∈ I) (hx : x ∈ D) :\n"
        "    (∑ i ∈ I, adj j i) - 2 * (∑ i ∈ traceCol x, adj j i) =\n"
        "    if x = j then factor j else 0 := by\n"
        "  have hs : (∑ i ∈ I, adj j i) = total j := sums ⟨_,mem_range.mp hj⟩\n"
        "  rw [hs,point_eq hx]\n"
        "  exact checked (mem_range.mp hj) ⟨_,mem_range.mp hx⟩\n\n"
        "noncomputable def score (w : ℕ → ℝ) (i : ℕ) :=\n"
        "  (∑ x ∈ D, w x) - 2 * ∑ x ∈ R i, w x\n\n"
        "lemma expansion (d : ℕ → ℝ) {j : ℕ} (hj : j ∈ I) :\n"
        "    (∑ i ∈ I, (adj j i : ℝ) * score d i) =\n"
        "      ∑ x ∈ D, if j = x then (factor j : ℝ) * d x else 0 := by\n"
        "  have he (i : ℕ) :\n"
        "      (adj j i : ℝ) * score d i =\n"
        "        ∑ x ∈ D, ((adj j i : ℝ) - 2 * if hit x i then (adj j i : ℝ) else 0) * d x := by\n"
        "    rw [score,R,sum_filter]\n"
        "    simp only [sub_mul,mul_assoc,ite_mul,zero_mul,sum_sub_distrib,← mul_sum]\n"
        "    rw [mul_sub, mul_left_comm _ 2]\n"
        "    simp only [mul_sum,mul_ite,mul_zero]\n"
        "  simp_rw [he]\n"
        "  rw [sum_comm]\n"
        "  have hx (x) (h : x ∈ D) : (∑ i ∈ I, ((adj j i : ℝ) -\n"
        "      2 * if hit x i then (adj j i : ℝ) else 0) * d x) =\n"
        "      if j = x then (factor j : ℝ) * d x else 0 := by\n"
        "    have hc : (∑ i ∈ I, (adj j i : ℝ)) - 2 * (∑ i ∈ traceCol x, (adj j i : ℝ)) =\n"
        "        if x = j then (factor j : ℝ) else 0 := by exact_mod_cast column hj h\n"
        "    rw [← sum_mul,sum_sub_distrib,← mul_sum,← sum_filter]\n"
        "    unfold traceCol at hc\n"
        "    simp only [hc,ite_mul,zero_mul,eq_comm (a:=x)]\n"
        "  exact sum_congr rfl hx\n\n"
        "lemma from_zero (d : ℕ → ℝ) (h : ∀ i ∈ I, score d i = 0) : ∀ x ∈ D, d x = 0 := by\n"
        "  intro x hx\n"
        "  have hx' : x < 171 := mem_range.mp hx\n"
        "  have eq := expansion d (j:=x) (mem_range.mpr (by omega))\n"
        "  rw [sum_eq_zero (fun i hi => by rw [h i hi,mul_zero]),sum_ite_eq,ite_eq_left hx] at eq\n"
        "  have nz : factor x ≠ 0 := factors ⟨x,hx'⟩\n"
        "  have hn : (factor x : ℝ) ≠ 0 := by exact_mod_cast nz\n"
        "  exact (mul_eq_zero.mp eq.symm).resolve_left hn\n\n"
        "def vec (i : ℕ) (l : Fin 4) := adj (171 + l.val) i\n\n"
        "lemma annihilate (d : ℕ → ℝ) (l : Fin 4) :\n"
        "    ∑ i ∈ I, (vec i l : ℝ) * score d i = 0 := by\n"
        "  unfold vec\n"
        "  rw [expansion d (mem_range.mpr (by omega))]\n"
        "  refine sum_eq_zero fun x hx => ?_\n"
        "  have : x < 171 := mem_range.mp hx\n"
        "  rw [ite_eq_right (by omega)]\n\n"
        "end OE01Frame\n"
    )
    write_lf(OE01 / "Inverse.lean", inv_txt)

    # 4. Dense.lean
    dense_txt = (JR11 / "Dense.lean").read_text(encoding="utf-8")
    dense_txt = dense_txt.replace("Jr11.Inverse", "Oe01.Inverse")
    dense_txt = dense_txt.replace("JR11Frame", "OE01Frame")
    dense_txt = dense_txt.replace("if i < 28 then [false] else [false,true]",
                                  f"if i < {nP} then [false] else [false,true]")
    dense_txt = dense_txt.replace("hu : u = true → 28 ≤ i", f"hu : u = true → {nP} ≤ i")
    dense_txt = dense_txt.replace("hv : v = true → 28 ≤ j", f"hv : v = true → {nP} ≤ j")
    dense_txt = dense_txt.replace("hw : w = true → 28 ≤ k", f"hw : w = true → {nP} ≤ k")
    write_lf(OE01 / "Dense.lean", dense_txt)

    # 5. DenseChecks.lean (split 0..nP into chunks of 4, nP..175 into chunks of 12)
    dc_defs = []
    dc_disp = []
    idx = 0
    cid = 0
    while idx < nP:
        cnt = min(4, nP - idx)
        dc_defs.append(
            f"set_option maxHeartbeats 250000000 in\n"
            f"set_option maxRecDepth 16384 in\n"
            f"lemma rootPass{cid} : ∀ z : Fin {cnt}, rootTest ({idx} + z.val) = true := by decide +kernel\n"
        )
        dc_disp.append(
            f"  by_cases h{cid} : i < {idx + cnt}\n"
            f"  · have h : rootTest ({idx} + (i - {idx})) = true := rootPass{cid} ⟨i - {idx}, by omega⟩\n"
            f"    rwa [show {idx} + (i - {idx}) = i by omega] at h"
        )
        idx += cnt
        cid += 1
    while idx < 175:
        cnt = min(12, 175 - idx)
        dc_defs.append(
            f"set_option maxHeartbeats 250000000 in\n"
            f"set_option maxRecDepth 16384 in\n"
            f"lemma rootPass{cid} : ∀ z : Fin {cnt}, rootTest ({idx} + z.val) = true := by decide +kernel\n"
        )
        if idx + cnt < 175:
            dc_disp.append(
                f"  by_cases h{cid} : i < {idx + cnt}\n"
                f"  · have h : rootTest ({idx} + (i - {idx})) = true := rootPass{cid} ⟨i - {idx}, by omega⟩\n"
                f"    rwa [show {idx} + (i - {idx}) = i by omega] at h"
            )
        else:
            dc_disp.append(
                f"  have h : rootTest ({idx} + (i - {idx})) = true := rootPass{cid} ⟨i - {idx}, by omega⟩\n"
                f"  rwa [show {idx} + (i - {idx}) = i by omega] at h"
            )
        idx += cnt
        cid += 1

    dc_txt = (
        "import Conjectures.TriangleLogSaving.Oe01.Dense\n\n"
        "/- SPDX-License-Identifier: Apache-2.0\n"
        "Adapted from Conjectures.TriangleLogSaving.Jr11.DenseChecks (cyrofan). -/\n\n"
        "namespace OE01Frame\n\n"
        + "\n".join(dc_defs)
        + "\nlemma rootPass {i : ℕ} (hi : i < 175) : rootTest i = true := by\n"
        + "\n".join(dc_disp)
        + "\n\nend OE01Frame\n"
    )
    write_lf(OE01 / "DenseChecks.lean", dc_txt)

    # 6. Clique.lean
    cliq_txt = (JR11 / "Clique.lean").read_text(encoding="utf-8")
    cliq_txt = cliq_txt.replace("Jr11.Dense", "Oe01.Dense")
    cliq_txt = cliq_txt.replace("JR11Frame", "OE01Frame")
    cliq_txt = cliq_txt.replace("28 ≤ a.val → 28 ≤ b.val", f"{nP} ≤ a.val → {nP} ≤ b.val")
    cliq_txt = cliq_txt.replace("Fin 28", f"Fin {nP}")
    cliq_txt = cliq_txt.replace("28 ≤ i", f"{nP} ≤ i")
    cliq_txt = cliq_txt.replace("28 ≤ j", f"{nP} ≤ j")
    cliq_txt = cliq_txt.replace("28 ≤ r", f"{nP} ≤ r")
    cliq_txt = cliq_txt.replace("28 ≤ t", f"{nP} ≤ t")
    write_lf(OE01 / "Clique.lean", cliq_txt)

    # 7. Screen.lean
    scr_txt = (JR11 / "Screen.lean").read_text(encoding="utf-8")
    scr_txt = scr_txt.replace("Jr11.Rows", "Oe01.Rows")
    scr_txt = scr_txt.replace("JR11Frame", "OE01Frame")
    head_end = scr_txt.index("set_option maxHeartbeats 245000000 in\nset_option maxRecDepth 16384 in\nlemma safe0")
    tail_start = scr_txt.index("lemma local_clash")
    head = scr_txt[:head_end]
    tail = scr_txt[tail_start:]
    head = head.replace("hp : p < 28) (hq : q < 28", f"hp : p < {nP}) (hq : q < {nP}")
    head = head.replace("List.range 28", f"List.range {nP}")
    tail = tail.replace("p < 28) (hq : q < 28", f"p < {nP}) (hq : q < {nP}")
    tail = tail.replace("Fin 28", f"Fin {nP}")
    s_defs = []
    s_disp = []
    for p in range(nP):
        s_defs.append(
            f"set_option maxHeartbeats 245000000 in\n"
            f"set_option maxRecDepth 16384 in\n"
            f"lemma safe{p} : ∀ z : Fin 1, safeRow ({p} + z.val) = true := by decide +kernel\n"
        )
        if p + 1 < nP:
            s_disp.append(
                f"  by_cases h{p} : i < {p + 1}\n"
                f"  · have h : safeRow ({p} + (i - {p})) = true := safe{p} ⟨i - {p}, by omega⟩\n"
                f"    rwa [show {p} + (i - {p}) = i by omega] at h"
            )
        else:
            s_disp.append(
                f"  have h : safeRow ({p} + (i - {p})) = true := safe{p} ⟨i - {p}, by omega⟩\n"
                f"  rwa [show {p} + (i - {p}) = i by omega] at h"
            )
    scr_mid = (
        "\n".join(s_defs)
        + f"\nlemma safe {{i : ℕ}} (hi : i < {nP}) : safeRow i = true := by\n"
        + "\n".join(s_disp)
        + "\n\n"
    )
    write_lf(OE01 / "Screen.lean", head + scr_mid + tail)

    # 8. Pairs.lean
    pairs_txt = (JR11 / "Pairs.lean").read_text(encoding="utf-8")
    pairs_txt = pairs_txt.replace("Jr11.Screen", "Oe01.Screen")
    pairs_txt = pairs_txt.replace("JR11Frame", "OE01Frame")
    st_start = pairs_txt.index("def splitTable : List ℕ :=")
    st_end = pairs_txt.index("\n\ndef hint (x y : ℕ)")
    st_body = "def splitTable : List ℕ :=\n  [\n" + ",\n".join(f"    {h}" for h in split_table) + "]"
    pairs_txt = pairs_txt[:st_start] + st_body + pairs_txt[st_end:]
    write_lf(OE01 / "Pairs.lean", pairs_txt)

    # 9. Recovery.lean
    rec_txt = (JR11 / "Recovery.lean").read_text(encoding="utf-8")
    rec_txt = rec_txt.replace("Jr11.Clique", "Oe01.Clique")
    rec_txt = rec_txt.replace("Jr11.Pairs", "Oe01.Pairs")
    rec_txt = rec_txt.replace("JR11Frame", "OE01Frame")
    rec_txt = rec_txt.replace("hp : p < 28) (hq : q < 28", f"hp : p < {nP}) (hq : q < {nP}")
    write_lf(OE01 / "Recovery.lean", rec_txt)

    # 10. Transport.lean
    tr_txt = (JR11 / "Transport.lean").read_text(encoding="utf-8")
    tr_txt = tr_txt.replace("JR11Code", "OE01Code")
    tr_txt = tr_txt.replace("1013", "984")
    tr_txt = tr_txt.replace("169", "166")
    # Update comment attribution cleanly
    tr_txt = tr_txt.replace(
        "Here we use the increasing order of the primes in the domain and prove\n"
        "a transport result for arbitrary certified families of 175 rows.",
        "Adapted from Conjectures.TriangleLogSaving.Jr11.Transport (cyrofan).\n"
        "Restricted to the first 166 primes (below 984) for OE01."
    )
    write_lf(OE01 / "Transport.lean", tr_txt)

    # 11. Coding.lean
    ent_body = "  [\n" + ",\n".join(f"    ({p},{m})" for p, m in entries) + "]"
    cod_txt = (
        "import Conjectures.TriangleLogSaving.Oe01.Transport\n"
        "import Conjectures.TriangleLogSaving.Oe01.Rows\n\n"
        "/- SPDX-License-Identifier: Apache-2.0\n"
        "Adapted from Conjectures.TriangleLogSaving.Jr11.Coding (cyrofan).\n"
        "Explicit transposed encoding over the first 166 primes for OE01.\n"
        "Bits of the switch select the rows represented by their complements. -/\n\n"
        "namespace OE01Frame\n"
        "open Finset\n"
        "open Puncture (I mask mark)\n\n"
        f"def flips : ℕ := {flips}\n"
        "def entries : List (ℕ × ℕ) :=\n"
        f"{ent_body}\n\n"
        "set_option maxHeartbeats 8000000 in\n"
        "set_option maxRecDepth 8192 in\n"
        "lemma available : OE01Code.Correct entries := by decide +kernel\n\n"
        "set_option maxHeartbeats 60000000 in\n"
        "set_option maxRecDepth 16384 in\n"
        "lemma encoded : ∀ x : Fin 171,\n"
        "    OE01Code.observe flips (OE01Code.q x) entries = mask (cols x) := by decide +kernel\n\n"
        "lemma coding : OE01Code.Coded R flips entries := by\n"
        "  intro x hx j hj\n"
        "  have eq : OE01Code.observe flips (OE01Code.q x) entries = mask (cols x) :=\n"
        "    encoded ⟨x,mem_range.mp hx⟩\n"
        "  rw [eq,mark,← List.mem_toFinset]\n"
        "  change j ∈ points x ↔ x ∈ R j\n"
        "  have hd : x ∈ D := hx\n"
        "  rw [← point_eq hd,traceCol,mem_filter,mem]\n"
        "  exact ⟨fun h => ⟨hd,h.2⟩,fun h => ⟨hj,h.2⟩⟩\n\n"
        "end OE01Frame\n"
    )
    write_lf(OE01 / "Coding.lean", cod_txt)

    # 12. Oe01.lean (exact frozen statement from goldbach-cli prepare!)
    oe01_txt = (
        "import Mathlib\n"
        "import Conjectures.TriangleLogSaving.Oe01.DenseChecks\n"
        "import Conjectures.TriangleLogSaving.Oe01.Recovery\n"
        "import Conjectures.TriangleLogSaving.Oe01.Coding\n\n"
        "/- SPDX-License-Identifier: Apache-2.0\n"
        "Adapted from Conjectures.TriangleLogSaving.Jr11 (cyrofan) and Jg13 (minervaowl7),\n"
        "using By13 and Je01 (carl-joseph-lee) in goldbach-proofs.\n"
        "Color-first 16-atom design over the first 166 primes at 16814 with\n"
        f"{nP} parent measurements and {175 - nP} further readings. -/\n\n"
        "open OE01Frame Finset in\n"
        "theorem Conjectures.TriangleLogSaving.Oe01 : (open scoped Classical in\n"
        "let rows := fun N : ℕ => (Finset.range N).filter fun q =>\n"
        "  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)\n"
        "let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q\n"
        "let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0\n"
        "let Q := rows 16814\n"
        "let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)\n"
        "let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>\n"
        "  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card\n"
        "let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>\n"
        "  (∑ x ∈ D, if x ∈ U then -w x else w x)^2\n"
        "∃ H : Finset (Finset ℕ), H ⊆ (Finset.range 166).powerset ∧ H.card = 175 ∧\n"
        "  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good Q w → good Q v →\n"
        "    (∀ U ∈ H.erase E, sq Q (cut U) w = sq Q (cut U) v) → ∀ i ∈ Q, w i = v i) := by\n"
        "  classical\n"
        "  have recov : ∀ e ∈ range 175, ∀ w v : ℕ → ℝ, OE01Code.good OE01Code.D w →\n"
        "      OE01Code.good OE01Code.D v →\n"
        "      (∀ i ∈ range 175, i ≠ e →\n"
        "        OE01Code.reading (R i) w = OE01Code.reading (R i) v) →\n"
        "        ∀ x ∈ OE01Code.D, w x = v x := by\n"
        "    intro e he w v hw hv hs x hx\n"
        "    have eq (i) (hi : i ∈ Puncture.I) (hne : i ≠ e) :\n"
        "        score w i ^ 2 = score v i ^ 2 := by\n"
        "      rw [← readout,← readout]\n"
        "      exact hs i hi hne\n"
        "    have hm := make_scene hw.1 hv.1 hw.2 eq\n"
        "    exact sub_eq_zero.mp (recover (fun {a} ha => rootPass (i:=a) ha) he hm x hx)\n"
        "  obtain ⟨H,hsub,hcard,h⟩ :=\n"
        "    OE01Code.transport available coding inside row_size distinct recov\n"
        "  refine ⟨H,hsub,hcard,?_⟩\n"
        "  intro E he w v hw hv hs x hx\n"
        "  apply h E he w v hw hv _ x hx\n"
        "  intro U hu\n"
        "  have hh := hs U hu\n"
        "  simp only [ite_not] at hh\n"
        "  exact hh\n"
    )
    write_lf(BASE / "Oe01.lean", oe01_txt)
    print(f"Generated Oe01.lean + {num_packs + 10} helper files in {OE01}")


if __name__ == "__main__":
    main()
