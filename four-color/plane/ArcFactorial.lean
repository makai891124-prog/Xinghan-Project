import MassFormula

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {n : ℕ}

lemma read_range (P : I → I → Prop) (w : I → Hue) :
    -1 ≤ diskRead P id w ∧ diskRead P id w ≤ 1 := by
  unfold diskRead
  split
  next =>
    rcases sign_cases (pulse_square P (fun i => (w (id i)).2 = true)) with t|t <;>
      rw [t] <;> decide
  next => decide

lemma other_range (P : I → I → Prop) (w : I → Hue) (i : I) :
    -1 ≤ diskRead P id w + diskRead P id (oppositeBand w) ∧
    diskRead P id w + diskRead P id (oppositeBand w) ≤ 1 := by
  by_cases h : onBand id (bandBit P) w
  · have q : ¬onBand id (bandBit P) (oppositeBand w) := by
      intro d
      have e := (d i).trans (h i).symm
      simp [oppositeBand] at e
    rw [show diskRead P id (oppositeBand w) = 0 from ite_eq_right q,add_zero]
    exact read_range P w
  · rw [show diskRead P id w = 0 from ite_eq_right h,zero_add]
    exact read_range P _

lemma one_term_bound (w : Fin n → Hue) (i : Fin n) (B F : Fin n → Bool) :
    markWeight B F * diskRead (incidenceGrid B F) id w +
    markWeight B F * diskRead (incidenceGrid B F) id (oppositeBand w) ≤
      (layerTerm 0 B F : ℤ) := by
  rw [←mul_add,markWeight]
  split
  next t =>
    have e : endHeight B F = 0 := sub_eq_zero.mpr t.2.2
    rw [layerTerm,ite_eq_left e]
    have d := other_range (incidenceGrid B F) w i
    generalize diskRead (incidenceGrid B F) id w +
      diskRead (incidenceGrid B F) id (oppositeBand w) = a at d ⊢
    rcases (show a = -1 ∨ a = 0 ∨ a = 1 by omega) with rfl|rfl|rfl <;>
      simp only [mul_neg,mul_zero,mul_one] <;> omega
  next => rw [zero_mul]; omega

theorem kernel_factorial (i : Fin n) (w : Fin n → Hue) :
    bothKernel w ≤ (Nat.factorial (n+1) : ℤ) := by
  have r : layerMass n 0 = Nat.factorial (n+1) := by simpa using mass_formula n 0
  rw [←r,bothKernel,arcKernel,arcKernel,← Finset.sum_add_distrib,layerMass]
  simp only [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro B _
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun F _ => one_term_bound w i B F

theorem factorial_fraction [Fintype V] {E : Finset (V × V)} {u : Fin n → V}
    {a b : Fin n} (z : diskOrderOn E u) (e : followsRim E u)
    (first : ∀ k, a ≤ k) (last : ∀ k, k ≤ b) :
    2 * (validRows E).card ≤ (linkedRows E (u a) (u b)).card * Nat.factorial (n+1) := by
  exact_mod_cast kernel_bound z e first last _ (kernel_factorial a)

end Xinghan.Plane
