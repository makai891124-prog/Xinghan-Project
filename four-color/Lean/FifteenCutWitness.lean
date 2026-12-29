import FifteenCutChart

/-!
共同允许两处并不推出全部三处都行。在另一个例子中，即使片段和余下点数相同，一列后续也不一定能分出它们。
-/
namespace Xinghan.Marked.Cut

open Wheel

theorem unchanged_sum : shift (make [0,2,3])=0 ∧ shift (make [0,3,2])=0 ∧
    solo (make [0,2,3])=0 ∧ solo (make [0,3,2])=1 := by decide

theorem triangular (i : Nat) (a : i≤2) :
    (allows 0 (i+shift (make [0])) ↔ i≠0) ∧
    (allows 0 (i+shift (make [0,2])) ↔ i≠2) ∧
    (allows 1 (i+shift (make [0,2,3])) ↔ i≠1) := by
  have l : shift (make [0])= -1 := by rfl
  have b : shift (make [0,2])=0 := by rfl
  rw [l,b,unchanged_sum.1]
  unfold allows
  omega

theorem one_too_short : key (make [2])≠key (make [4]) ∧
    shift (make [2])=shift (make [4]) ∧
    ∀ t : Strip, t.length=1 → solo (make [2]++t)=solo (make [4]++t) := by
  refine ⟨by decide,rfl,?_⟩
  intro t h
  obtain ⟨⟨d,r⟩,rfl⟩ := List.length_eq_one_iff.mp h
  by_cases k : d+r=0
  · have a : d=0 := by omega
    have b : r=0 := by omega
    subst d;subst r;rfl
  have e (u : Strip) (l : shift u=1) : solo (u++[(d,r)])=0 := by
    have z : solo (u++[(d,r)])≠1 := by
      intro w
      have q := must_balance w
      rw [shift_join,one_charge,l] at q
      omega
    unfold solo at *
    cases p : decide (fixed (u++[(d,r)])=1) <;> rw [p] at z <;> first | rfl | exact (z rfl).elim
  rw [e _ rfl,e _ rfl]

theorem true_length : (make [1,2]).length=2 ∧ (make [0,5]).length=2 ∧
    shift (make [1,2])=shift (make [0,5]) ∧
    same (make [1,2]) (make [2]) ∧ same (make [0,5]) (make [4]) ∧
    solo (make [1,2]++make [0,3])=1 ∧ solo (make [0,5]++make [0,3])=0 := by
  refine ⟨rfl,rfl,rfl,?_,?_,rfl,rfl⟩ <;> intro i h <;>
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> rfl

end Xinghan.Marked.Cut
