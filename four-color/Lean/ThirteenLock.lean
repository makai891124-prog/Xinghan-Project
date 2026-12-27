import ThirteenDisjoint
import ThirteenTrio

/-!
# 把两列不相交还原为同一实际自由分量上的两个取向

交换取色见证的次序是允许的。这里会得到对每一对索引都成立的关系，
从而两批实现各自整批锁定一个真实的自由位。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}


def Panel.low (P : Panel G v x l f c) (σ : Bits G v x l c) (u : V) :=
  P.start σ u = f A ∨ P.start σ u = f B

theorem Panel.low_iff (P : Panel G v x l f c) (σ τ : Bits G v x l c) (u : V) :
    (P.low σ u ↔ P.low τ u) ↔ P.start σ u = P.start τ u := by
  unfold low
  have ac : f A ≠ f C := fun h => nomatch P.chart.separate h
  have bc : f B ≠ f C := fun h => nomatch P.chart.separate h
  have ad : f A ≠ f D := fun h => nomatch P.chart.separate h
  have bd : f B ≠ f D := fun h => nomatch P.chart.separate h
  by_cases k : mask c u = (f B).1
  · have := P.bc_two k σ
    have := P.bc_two k τ
    grind only
  have := P.ad_two k σ
  have := P.ad_two k τ
  grind only

theorem Panel.not_low (P : Panel G v x l f c) (σ : Bits G v x l c) (u : V) :
    ¬ P.low σ u ↔ P.start σ u = f D ∨ P.start σ u = f C := by
  unfold low
  obtain ⟨i,h⟩ := Fixed.named P.chart (P.start σ u)
  rw [← h]
  have sep (j : Ink) : f i = f j ↔ i = j := ⟨fun e => P.chart.separate e,congrArg f⟩
  simp only [sep]
  cases i <;> simp

theorem Panel.has_low (P : Panel G v x l f c) (φ : α → Bits G v x l c) (u : V) :
    ((P.part φ u).a ∨ (P.part φ u).b ↔ ∃ i, P.low (φ i) u) ∧
    ((P.part φ u).d ∨ (P.part φ u).c ↔ ∃ i, ¬ P.low (φ i) u) := by
  simp only [P.not_low,part,exists_or]
  simp only [low,exists_or,true_and]

theorem Panel.vertex_split (P : Panel G v x l f c)
    (miss : ¬ ((P.frame u).columns (P.part φ u) (P.part ψ u)).overlap) (i j : α) :
    ((P.frame u).ad ∨ ¬P.rSide u) ∧
    (P.start (φ i) u = P.start (ψ j) u ↔ (P.frame u).twisted) := by
  obtain ⟨ha,hb⟩ := P.has_low φ u
  obtain ⟨hc,hd⟩ := P.has_low ψ u
  have l₁ : P.low (φ i) u → (P.part φ u).a ∨ (P.part φ u).b := fun h => ha.mpr ⟨i,h⟩
  have l₂ : ¬P.low (φ i) u → (P.part φ u).d ∨ (P.part φ u).c := fun h => hb.mpr ⟨i,h⟩
  have r₁ : P.low (ψ j) u → (P.part ψ u).a ∨ (P.part ψ u).b := fun h => hc.mpr ⟨j,h⟩
  have r₂ : ¬P.low (ψ j) u → (P.part ψ u).d ∨ (P.part ψ u).c := fun h => hd.mpr ⟨j,h⟩
  have only : (P.frame u).twisted → ¬(P.part ψ u).b ∧ ¬(P.part ψ u).c := by
    intro h
    have main : ¬(P.frame u).bc := (P.frame_good u).mp (.inl h.2.1)
    have to {k : Ink} : (∃ i, P.start (ψ i) u = f k) → P.can u k := fun ⟨i,e⟩ => ⟨ψ i,e⟩
    exact ⟨fun g => main (.inl (to g)),fun g => main (.inr (to g))⟩
  rw [← P.low_iff]
  change ((P.frame u).ad ∨ ¬(P.frame u).side) ∧ _
  simp only [Frame.columns,Window.overlap] at miss
  grind only

theorem Panel.at_tag (P : Panel G v x l f c) (tagged : tag (cut G v).edge (lanePin x l) c u = some j)
    (σ τ : Bits G v x l c) : P.start σ u = P.start τ u ↔ σ j = τ j := by
  simp [start,realize,tagged,BitFiber.read,change]

def Panel.fixedEnds (P : Panel G v x l f c) (φ ψ : α → Bits G v x l c) (u : V)
    (j : K G v x l c) (b d : Bool) :=
  u ∈ l ∧ tag (cut G v).edge (lanePin x l) c u = some j ∧
  ((P.frame u).ad ∨ ¬P.rSide u) ∧
  (b = d ↔ (P.frame u).ad ∧ P.rSide u) ∧
  (∀ i, φ i j = b) ∧ (∀ i, ψ i j = d)

theorem Panel.lock_of_fail (P : Panel G v x l f c) [Nonempty α]
    (fail : ¬ P.compatible φ ψ) : ∃ u j b d, P.fixedEnds φ ψ u j b d := by
  let o : α := Classical.choice inferInstance
  obtain ⟨a,ma,miss⟩ : ∃ a ∈ l, ¬ ((P.frame a).columns (P.part φ a) (P.part ψ a)).overlap := by
    apply byContradiction
    exact fun no => fail fun a m => byContradiction fun q => no ⟨a,m,q⟩
  have split := P.vertex_split miss
  have free : tag (cut G v).edge (lanePin x l) c a ≠ none := by
    intro no
    have e : P.start (φ o) a = P.start (ψ o) a := by simp [start,realize,no,BitFiber.read]
    exact P.frame_free.mpr (.inl ((split o o).2.mp e).2) no
  obtain ⟨j,tj⟩ := Option.ne_none_iff_exists'.mp free
  have tw : (P.frame a).twisted ↔ (P.frame a).ad ∧ P.rSide a := by
    have f := P.frame_free.mp free
    have g := P.frame_good a
    change _ ↔ (P.frame a).ad ∧ (P.frame a).side
    unfold Frame.twisted Frame.good Frame.ad Frame.bc at *
    grind only
  have bits (i k) : φ i j = ψ k j ↔ (P.frame a).ad ∧ P.rSide a :=
    (P.at_tag tj _ _).symm.trans ((split i k).2.trans tw)
  refine ⟨a,j,φ o j,ψ o j,ma,tj,(split o o).1,bits o o,?_,?_⟩
  · intro i
    have eq := (bits i o).trans (bits o o).symm
    by_cases h : φ i j = ψ o j
    · exact h.trans (eq.mp h).symm
    exact (Bool.eq_not_of_ne h).trans (Bool.eq_not_of_ne (mt eq.mpr h)).symm
  intro k
  have eq := (bits o k).trans (bits o o).symm
  by_cases h : φ o j = ψ k j
  · exact h.symm.trans (eq.mp h)
  exact (Bool.eq_not_of_ne (Ne.symm h)).trans
    (Bool.eq_not_of_ne (Ne.symm (mt eq.mpr h))).symm

theorem Panel.same_lock (P : Panel G v x l f c) [Nonempty α] (bad : ¬ DoubleUse G v)
    (rim : RimLaw (cut G v).edge x) (h : P.bothSteps Q φ ψ χ) :
    ∃ u j b d, P.fixedEnds φ ψ u j b d :=
  P.lock_of_fail (P.incompatible (Q := Q) bad rim h)

end Xinghan.Joint
