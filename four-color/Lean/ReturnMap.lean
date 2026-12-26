import TenExit

/-!
# 在同一份起点坐标中读取十步输出

固定一个第一位块，全部位包括 BC 和 AD，联立检验只使用 BC 位。
每一位使用起点时的同一批实际顶点。只有两轮均受阻时，才把输出看成块内回返。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph Supports cut DoubleUse)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 back5 lanePin laneSupport switchCube)
open Xinghan.Twin (K)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u z : V}

abbrev Bits (G : Graph V) (v : V) (x : Seat → V) (l : List V) (c : V → Color) :=
  K G v x l c → Bool

structure Setup (G : Graph V) (v : V) (x : Seat → V) (l : List V)
    (f : Ink → Color) (c : V → Color) : Prop where
  wheel : Wheel G v x
  finite : Supports (cut G v) l
  proper : Good G v c
  chart : Chart (c ∘ x) p f
  pair : (f B).1 = (f C).1
  masks : ∃ m n, TwoMasks (cut G v).edge (lanePin x l) c m n

variable {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i : K G v x l c}

noncomputable def Setup.keys (_ : Setup G v x l f c) :=
  ids (laneSupport x l) (cut G v).edge c

noncomputable def Setup.owner (_ : Setup G v x l f c) (u : V) :=
  if mask c u = (f B).1 then tag (cut G v).edge (lanePin x l) c u else none

noncomputable def Setup.bc (P : Setup G v x l f c) :=
  P.keys.filter (fun i => decide (∃ u, P.owner u = some i))

noncomputable def Setup.start (_ : Setup G v x l f c) (σ : Bits G v x l c) :=
  realize (cut G v).edge (lanePin x l) c σ

noncomputable def Setup.half (P : Setup G v x l f c) (σ : Bits G v x l c) :=
  back5 G v x f (P.start σ) l

noncomputable def Setup.last (P : Setup G v x l f c) (σ : Bits G v x l c) :=
  back5 G v x f (P.half σ) l

def Setup.live (P : Setup G v x l f c) (σ : Bits G v x l c) : Prop :=
  Stuck5 G v x f (P.start σ) ∧ Stuck5 G v x f (P.half σ)

noncomputable def Setup.out (P : Setup G v x l f c) (σ : Bits G v x l c) :=
  extract (cut G v).edge (lanePin x l) c (P.last σ)

def Setup.exitAt (P : Setup G v x l f c) (σ : Bits G v x l c) : Prop :=
  Twin.Witness G v x l f (P.start σ) ∨
    (Stuck5 G v x f (P.start σ) ∧ Twin.Witness G v x l f (P.half σ))

theorem Setup.exit_of_dead (P : Setup G v x l f c) (stop : ¬ P.live σ) :
    P.exitAt σ := by
  have h := valid (pin := lanePin x l) P.proper σ
  have chart := Twin.chart_of_same P.chart h.2.1
  by_cases j : Stuck5 G v x f (P.start σ)
  · obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite h.1 chart j
    exact Or.inr ⟨j,Twin.first_witness P.wheel P.finite hd (Twin.chart_of_same chart sd)
      (fun jd => stop ⟨j,jd⟩)⟩
  exact Or.inl (Twin.first_witness P.wheel P.finite h.1 chart j)

theorem Setup.wins (P : Setup G v x l f c) (h : P.exitAt σ) : DoubleUse G v :=
  h.elim (fun a => a.2.2) (fun a => a.2.2.2)

theorem Setup.key_nd (P : Setup G v x l f c) : P.keys.Nodup := ids_nd _ _ _
theorem Setup.key_mem (P : Setup G v x l f c) (i) : i ∈ P.keys := ids_all _ _ _ i
theorem Setup.bc_nd (P : Setup G v x l f c) : P.bc.Nodup := P.key_nd.filter _
theorem Setup.bc_iff (P : Setup G v x l f c) :
    i ∈ P.bc ↔ ∃ u, P.owner u = some i := by
  simp [Setup.bc,P.key_mem]

theorem Setup.return_cell (P : Setup G v x l f c) (h : P.live σ) :
    Cell (cut G v).edge (lanePin x l) c (P.last σ) := by
  obtain ⟨m,n,two⟩ := P.masks
  have a := valid (pin := lanePin x l) P.proper σ
  have b : TwoMasks (cut G v).edge (lanePin x l) (P.start σ) m n :=
    fun y hy sy => two _ hy (fun j h => (sy j h).trans (a.2.1 j h))
  have cell := Twin.two_laps_cell P.wheel P.finite a.1 (Twin.chart_of_same P.chart a.2.1)
    P.pair b h.1 h.2
  exact ⟨cell.1,fun j g => (cell.2.1 j g).trans (a.2.1 j g),cell.2.2.trans a.2.2⟩

theorem Setup.out_exact (P : Setup G v x l f c) (h : P.live σ) :
    P.start (P.out σ) = P.last σ := recover P.proper (P.return_cell h)

theorem Setup.bit_eq (P : Setup G v x l f c) (e : tag (cut G v).edge (lanePin x l) c u = some i) :
    P.start σ u = P.start τ u ↔ σ i = τ i := by
  simp [Setup.start,realize,e,change,BitFiber.read]

theorem Setup.owner_tag (P : Setup G v x l f c) (h : P.owner u = some i) :
    mask c u = (f B).1 ∧ tag (cut G v).edge (lanePin x l) c u = some i := by
  unfold Setup.owner at h
  split at h
  · exact ⟨by assumption,h⟩
  · contradiction

theorem Setup.turn_iff (P : Setup G v x l f c) (h : P.live σ)
    (e : P.owner u = some i) :
    P.last σ u ≠ P.start σ u ↔ P.out σ i ≠ σ i := by
  rw [← P.out_exact h]
  exact not_congr (P.bit_eq (P.owner_tag e).2)

theorem Setup.return_changes (P : Setup G v x l f c) (disk : Ten.Disk (cut G v).edge x)
    (h : P.live σ) : ∃ i ∈ P.bc, P.out σ i ≠ σ i := by
  obtain ⟨m,n,two⟩ := P.masks
  have a := valid (pin := lanePin x l) P.proper σ
  have b : TwoMasks (cut G v).edge (lanePin x l) (P.start σ) m n :=
    fun y hy sy => two _ hy (fun j g => (sy j g).trans (a.2.1 j g))
  obtain ⟨u,old,_,diff⟩ := Twin.needs_free_bc disk P.wheel P.finite a.1
    (Twin.chart_of_same P.chart a.2.1) P.pair b h.1 h.2
  have eq : mask c u = (f B).1 := old.elim (fun g => (congrArg Prod.fst g).trans rfl)
    (fun g => (congrArg Prod.fst g).trans P.pair.symm)
  change P.last σ u ≠ P.start σ u at diff
  cases g : tag (cut G v).edge (lanePin x l) c u with
  | none =>
    rw [← P.out_exact h] at diff
    simp [Setup.start,realize,g,BitFiber.read] at diff
  | some i =>
    have o : P.owner u = some i := by simp [Setup.owner,eq,g]
    exact ⟨i,P.bc_iff.mpr ⟨u,o⟩,(P.turn_iff h o).mp diff⟩

end Xinghan.Joint
