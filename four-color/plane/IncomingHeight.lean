import NestedCuts

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {B F : I → Bool}

def flagValue (b : Bool) : ℤ := if b then 1 else 0

def beforeHeight (B F : I → Bool) (i : I) : ℤ :=
  (∑ j, if j < i then flagValue (F j) else 0) -
  (∑ j, if j < i then flagValue (B j) else 0)

def passed (z : DiskOrder P) (B : I → Bool) := fun i => B (visits z i)

def stepPart (z : DiskOrder P) (B : I → Bool) (k i : I) :=
  (if priorVisit z i < k then flagValue (B i) else 0) -
  (if i < k then flagValue (B i) else 0)

lemma height_parts (z : DiskOrder P) (B : I → Bool) (k : I) :
    beforeHeight B (passed z B) k = ∑ i, stepPart z B k i := by
  rw [beforeHeight,← Equiv.sum_comp (visits z).symm
    (fun j => if j < k then flagValue (passed z B j) else 0),←Finset.sum_sub_distrib]
  simp only [passed,stepPart,priorVisit,Equiv.apply_symm_apply]
  rfl

def toggleBit (i : I) (B : I → Bool) (j : I) := if j = i then !(B j) else B j

omit [Fintype I] in
lemma toggle_back (i : I) (B : I → Bool) : toggleBit i (toggleBit i B) = B := by
  funext j
  unfold toggleBit
  split <;> simp

lemma toggle_else (z : DiskOrder P) (B : I → Bool) (i j : I) :
    beforeHeight (toggleBit i B) (passed z (toggleBit i B)) j -
      beforeHeight B (passed z B) j =
    stepPart z (toggleBit i B) j i - stepPart z B j i := by
  rw [height_parts,height_parts,←Finset.sum_sub_distrib]
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro k _ d
  simp [stepPart,toggleBit,d]

lemma toggle_far (z : DiskOrder P) (B : I → Bool) (d : j ≠ i) (s : ¬seesBit z i j) :
    beforeHeight (toggleBit i B) (passed z (toggleBit i B)) j =
    beforeHeight B (passed z B) j := by
  have p : priorVisit z i < j ↔ i < j := by
    constructor
    · intro r
      exact lt_of_not_ge fun t => s (.inl ⟨r,lt_of_le_of_ne t d⟩)
    · exact fun r => lt_of_not_ge fun t => s (.inr ⟨r,t⟩)
  apply sub_eq_zero.mp
  rw [toggle_else]
  simp [stepPart,p]

lemma toggle_self (z : DiskOrder P) (B : I → Bool) (i : I) :
    beforeHeight (toggleBit i B) (passed z (toggleBit i B)) i -
      beforeHeight B (passed z B) i =
      if shuts P i then 1 - 2 * flagValue (B i) else 0 := by
  rw [toggle_else]
  by_cases h : shuts P i <;> cases e : B i <;>
    simp [stepPart,←prior_shuts,h,toggleBit,e,flagValue]

def localFactor (B F : I → Bool) (i : I) : ℤ :=
  if B i then -beforeHeight B F i else beforeHeight B F i + 2

lemma local_far (z : DiskOrder P) (B : I → Bool) (d : j ≠ i) (s : ¬seesBit z i j) :
    localFactor (toggleBit i B) (passed z (toggleBit i B)) j =
    localFactor B (passed z B) j := by
  rw [localFactor,localFactor,toggle_far z B d s,show toggleBit i B j = B j from ite_eq_right d]

theorem local_total (z : DiskOrder P) (B : I → Bool) (i : I) :
    localFactor B (passed z B) i + localFactor (toggleBit i B) (passed z (toggleBit i B)) i =
      if shuts P i then 1 else 2 := by
  have r := toggle_self z B i
  rw [localFactor,localFactor,show toggleBit i B i = !(B i) from ite_eq_left rfl]
  by_cases h : shuts P i <;> cases e : B i <;> simp [h,e,flagValue] at r ⊢ <;> omega

end Xinghan.Plane
