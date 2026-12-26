import SharedOnto
import CoherentJoint

/-!
# 中间截面上单个自由分量的净量守恒

固定同一张面表，把第五步一个自由分量的翻转拉回到真实起点。
若每个 BC 净量只读中间的一个指定顶点，则只有读到该分量的项能改变。
因此非零变化必须在这一组内部找到方向相反的项，每方的绝对变化至少为五。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {fs : List (Ten.Face V)}
  {σ τ : Bits G v x l c} {i : K G v x l c}

theorem Setup.middle_flip (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (σ : Bits G v x l c) (k : K G v x l (P.half σ)) :
    ∃ τ, ∀ u, P.half σ u ≠ P.half τ u ↔
      tag (cut G v).edge (lanePin x l) (P.half σ) u = some k := by
  have h : P.live σ := byContradiction fun no => bad (P.wins (P.exit_of_dead no))
  let bit : K G v x l (P.half σ) → Bool := fun j => decide (j = k)
  have cell := valid (pin := lanePin x l) (P.half_valid h).1 bit
  obtain ⟨τ,e⟩ := P.half_onto bad cell
  refine ⟨τ,fun u => ?_⟩
  rw [e,realize]
  cases tag (cut G v).edge (lanePin x l) (P.half σ) u with
  | none => simp [BitFiber.read,change]
  | some j =>
    by_cases eq : j = k
    · simp [BitFiber.read,bit,change,eq]
      intro e
      have impossible := congrArg Prod.snd e
      simp at impossible
    · simp [BitFiber.read,bit,change,eq]

theorem Setup.middle_balance (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (σ : Bits G v x l c)
    (k : K G v x l (P.half σ)) :
    ∃ τ, (∀ u, P.half σ u ≠ P.half τ u ↔
        tag (cut G v).edge (lanePin x l) (P.half σ) u = some k) ∧
      (P.bc.map fun j => P.net fs τ j - P.net fs σ j).sum = 0 ∧
      ∀ j ∈ P.bc, P.net fs τ j < P.net fs σ j →
        ∃ r ∈ P.bc, r ≠ j ∧ P.net fs σ r + 5 ≤ P.net fs τ r := by
  have all : ∀ ξ, P.live ξ := fun _ => byContradiction fun no => bad (P.wins (P.exit_of_dead no))
  obtain ⟨τ,flip⟩ := P.middle_flip bad σ k
  refine ⟨τ,flip,?_,fun _ mj drop => P.net_partner (all τ) (all σ) surface mj drop⟩
  rw [← ReturnWalsh.sum_diff,P.net_sum (all τ) surface,P.net_sum (all σ) surface]
  rfl

theorem Setup.middle_trade (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (z : K G v x l c → V)
    (keep : ∀ j ∈ P.bc, ∀ s t, P.half s (z j) = P.half t (z j) → P.net fs s j = P.net fs t j)
    (move : ∀ j ∈ P.bc, ∀ s t, P.half s (z j) ≠ P.half t (z j) → P.net fs s j ≠ P.net fs t j)
    (mi : i ∈ P.bc) {k : K G v x l (P.half σ)}
    (mark : tag (cut G v).edge (lanePin x l) (P.half σ) (z i) = some k) :
    ∃ τ, (∀ u, P.half σ u ≠ P.half τ u ↔
        tag (cut G v).edge (lanePin x l) (P.half σ) u = some k) ∧
      ∃ j ∈ P.bc, j ≠ i ∧ tag (cut G v).edge (lanePin x l) (P.half σ) (z j) = some k ∧
       ((P.net fs σ i + 5 ≤ P.net fs τ i ∧ P.net fs τ j + 5 ≤ P.net fs σ j) ∨
        (P.net fs τ i + 5 ≤ P.net fs σ i ∧ P.net fs σ j + 5 ≤ P.net fs τ j)) := by
  have all : ∀ ξ, P.live ξ := fun _ => byContradiction fun no => bad (P.wins (P.exit_of_dead no))
  obtain ⟨τ,flip,_,partner⟩ := P.middle_balance bad surface σ k
  have ne := move i mi σ τ ((flip _).mpr mark)
  refine ⟨τ,flip,?_⟩
  rcases Int.lt_or_gt_of_ne ne with up|down
  · obtain ⟨j,mj,diff,lt⟩ := P.net_partner (all σ) (all τ) surface mi up
    refine ⟨j,mj,diff,(flip _).mp ?_,.inl ⟨P.net_gap (all σ) (all τ) surface up,lt⟩⟩
    intro same
    have eq := keep j mj σ τ same
    omega
  · obtain ⟨j,mj,diff,lt⟩ := partner i mi down
    refine ⟨j,mj,diff,(flip _).mp ?_,.inr ⟨P.net_gap (all τ) (all σ) surface down,lt⟩⟩
    intro same
    have eq := keep j mj σ τ same
    omega

theorem Setup.middle_partner (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (z : K G v x l c → V)
    (keep : ∀ j ∈ P.bc, ∀ s t, P.half s (z j) = P.half t (z j) → P.net fs s j = P.net fs t j)
    (move : ∀ j ∈ P.bc, ∀ s t, P.half s (z j) ≠ P.half t (z j) → P.net fs s j ≠ P.net fs t j)
    (mi : i ∈ P.bc) {k : K G v x l (P.half σ)}
    (mark : tag (cut G v).edge (lanePin x l) (P.half σ) (z i) = some k) :
    ∃ j ∈ P.bc, j ≠ i ∧ tag (cut G v).edge (lanePin x l) (P.half σ) (z j) = some k := by
  obtain ⟨_,_,j,mj,diff,t,_⟩ := P.middle_trade bad surface z keep move mi mark
  exact ⟨j,mj,diff,t⟩


theorem Setup.middle_agree (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (eq : mask (P.half τ) = mask (P.half σ)) {a b : V}
    (t : tag (cut G v).edge (lanePin x l) (P.half σ) a =
         tag (cut G v).edge (lanePin x l) (P.half σ) b) :
    P.half σ a = P.half τ a ↔ P.half σ b = P.half τ b := by
  obtain ⟨ps,ss⟩ := P.half_valid hs
  obtain ⟨pt,st⟩ := P.half_valid ht
  have cell : Cell (cut G v).edge (lanePin x l) (P.half σ) (P.half τ) :=
    ⟨pt,fun j h => (st j h).trans (ss j h).symm,eq⟩
  have diff (u : V) : P.half σ u = P.half τ u ↔ difference (P.half σ) (P.half τ) u = false := by
    constructor
    · intro e
      simp [difference,e]
    · intro e
      apply Prod.ext (congrFun eq.symm u)
      simpa [difference] using e
  rw [diff a,diff b,← bit_at ps cell a,← bit_at ps cell b,t]

/-- 二值净量时，同一个配对对所有实现同时成立。 -/
theorem Setup.middle_complement (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (z : K G v x l c → V)
    (keep : ∀ j ∈ P.bc, ∀ s t, P.half s (z j) = P.half t (z j) → P.net fs s j = P.net fs t j)
    (move : ∀ j ∈ P.bc, ∀ s t, P.half s (z j) ≠ P.half t (z j) → P.net fs s j ≠ P.net fs t j)
    (binary : ∀ j ∈ P.bc, ∀ s, P.net fs s j = 0 ∨ P.net fs s j = 5)
    (common : ∀ t, mask (P.half t) = mask (P.half σ))
    (mi : i ∈ P.bc) {k : K G v x l (P.half σ)}
    (mark : tag (cut G v).edge (lanePin x l) (P.half σ) (z i) = some k) :
    ∃ j ∈ P.bc, j ≠ i ∧ tag (cut G v).edge (lanePin x l) (P.half σ) (z j) = some k ∧
      ∀ t, P.net fs t i + P.net fs t j = 5 := by
  obtain ⟨τ,_,j,mj,diff,same,trade⟩ := P.middle_trade bad surface z keep move mi mark
  have all : ∀ ξ, P.live ξ := fun _ => byContradiction fun no => bad (P.wins (P.exit_of_dead no))
  have bi := binary i mi σ
  have bj := binary j mj σ
  have base : P.net fs σ i + P.net fs σ j = 5 := by
    have ai := binary i mi τ
    have aj := binary j mj τ
    omega
  refine ⟨j,mj,diff,same,fun t => ?_⟩
  have agree := P.middle_agree (all σ) (all t) (common t) (mark.trans same.symm)
  by_cases e : P.half σ (z i) = P.half t (z i)
  · rw [← keep i mi σ t e,← keep j mj σ t (agree.mp e)]
    exact base
  · have ni := move i mi σ t e
    have nj := move j mj σ t (mt agree.mpr e)
    have ti := binary i mi t
    have tj := binary j mj t
    omega

end Xinghan.Joint
