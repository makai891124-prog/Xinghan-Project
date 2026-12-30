import TreeFans

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

/-- Only the two possible contacts with the opposite anchors matter.
    I and J describe the single pair of truth values to be avoided. -/
def guardAt (p q x y : Hue) (I J : Prop) :=
  x = p ∨ y = q ∨ ¬ ((x = q ↔ I) ∧ (y = p ↔ J))

lemma guard_flip {I J : Prop} :
    guardAt p q x y I J ↔ guardAt q p y x J I := by unfold guardAt; tauto

lemma two_spares (t : guardAt p q x y False False) :
    ∃ z : Hue, z ≠ x ∧ z ≠ y ∧ z ≠ p ∧ z ≠ q := by
  have a : x = p ∨ y = q ∨ x = q ∨ y = p := by unfold guardAt at t; tauto
  rcases a with m|m|m|m
  · obtain ⟨z,i,j,k⟩ := Kempe.three_miss x y q
    exact ⟨z,i,j,m ▸ i,k⟩
  · obtain ⟨z,i,j,k⟩ := Kempe.three_miss x y p
    exact ⟨z,i,j,k,m ▸ j⟩
  · obtain ⟨z,i,j,k⟩ := Kempe.three_miss x y p
    exact ⟨z,i,j,k,m ▸ i⟩
  · obtain ⟨z,i,j,k⟩ := Kempe.three_miss x y q
    exact ⟨z,i,j,m ▸ j,k⟩

variable {I J : Prop}

lemma shift_left (h : p ≠ q) (t : guardAt p q x y (¬ I) J) :
    ∃ z : Hue, z ≠ x ∧ z ≠ y ∧ z ≠ p ∧ guardAt p q z y I J := by
  by_cases a : y = q
  · obtain ⟨z,i,j,k⟩ := Kempe.three_miss x y p
    exact ⟨z,i,j,k,.inr (.inl a)⟩
  by_cases b : x = p
  · subst x
    by_cases m : I
    · obtain ⟨z,i,j,k⟩ := Kempe.three_miss p y q
      exact ⟨z,i,j,i,by unfold guardAt; tauto⟩
    · exact ⟨q,h.symm,(Ne.symm a),h.symm,.inr (.inr (fun d => m (d.1.mp rfl)))⟩
  have good {z : Hue} (u : z = q ↔ x ≠ q) : guardAt p q z y I J := by
    unfold guardAt at t ⊢
    tauto
  by_cases w : x = q
  · subst x
    obtain ⟨z,i,j,k⟩ := Kempe.three_miss q y p
    exact ⟨z,i,j,k,good (by simp [i])⟩
  exact ⟨q,(Ne.symm w),(Ne.symm a),h.symm,good (by simp [w])⟩

lemma shift_right (h : p ≠ q) (t : guardAt p q x y I (¬ J)) :
    ∃ z : Hue, z ≠ x ∧ z ≠ y ∧ z ≠ q ∧ guardAt p q x z I J := by
  obtain ⟨z,i,j,k,d⟩ := shift_left h.symm (guard_flip.mp t)
  exact ⟨z,j,i,k,guard_flip.mp d⟩

end Canopy

end Xinghan.Plane
