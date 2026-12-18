import TypicalTrial

/-! Conditional on the previous raw sign, every error word has a unique raw
continuation. Its full probability factors at every step, including the first. -/
open Seventh.Path
noncomputable section
namespace Ninth.Typical

theorem useX_bijective (p : ℝ) (b : Bool) : Function.Bijective (useX p b) := by
  unfold useX
  cases guess p b
  · simp
  · exact Function.Involutive.bijective (by intro c; cases c <;> rfl)

theorem flags_bijective (p : ℝ) (n : ℕ) (b : Bool) : Function.Bijective (flags p n b) := by
  apply (Finite.injective_iff_bijective).mp
  induction n generalizing b with
  | zero => intro x y _; exact Subsingleton.elim _ _
  | succ n ih =>
    intro x y e
    rw [flags,flags] at e
    have e₁ := congrFun e 0
    have e₂ := congrArg Fin.tail e
    simp only [Fin.cons_zero,Fin.tail_cons] at e₁ e₂
    have h := (useX_bijective p b).injective e₁
    rw [h] at e₂
    have t := ih (y 0) e₂
    exact (Fin.cons_self_tail x).symm.trans ((congrArg₂ Fin.cons h t).trans (Fin.cons_self_tail y))

theorem errors_onto (p : ℝ) (n : ℕ) (b : Bool) (w : Word n) :
    ∃ u : Tail (n+1), errors p (b,u) = w := by
  obtain ⟨c,hc⟩ := (useX_bijective p b).surjective w.1
  obtain ⟨t,ht⟩ := (flags_bijective p n c).surjective w.2
  exact ⟨Fin.cons c t, by simp only [errors,Fin.cons_zero,Fin.tail_cons,hc,ht,Prod.mk.eta]⟩

theorem image_all (p : ℝ) (n : ℕ) :
    (Finset.univ : Finset (Word (n+1))).image (errors p) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro w
  obtain ⟨u,h⟩ := errors_onto p n true w
  exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,h⟩

def iid (r : ℝ) : (n : ℕ) → Tail n → ℝ
  | 0, _ => 1
  | n+1, u => (if u 0 then r else 1-r)*iid r n (Fin.tail u)

theorem flags_probability (p : ℝ) (n : ℕ) (b : Bool) (u : Tail n) :
    weight p p n b u = iid (err p) n (flags p n b u) := by
  have e (b c : Bool) :
      transition p p b c = if useX p b c then err p else 1-err p := by
    by_cases h : 1-p ≤ p
    · cases b <;> cases c <;> simp [transition,useX,guess,h,err]
    · cases b <;> cases c <;> simp [transition,useX,guess,h,err,min_eq_left (le_of_not_ge h)]
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    simp only [weight,flags,iid,Fin.cons_zero,Fin.tail_cons,ih,e]

theorem errors_iid (p : ℝ) (n : ℕ) (b : Bool) (f : Tail n → ℝ) :
    ∑ u, weight p p n b u * f (flags p n b u) = ∑ t, iid (err p) n t * f t := by
  simp only [flags_probability]
  exact (Equiv.ofBijective _ (flags_bijective p n b)).sum_comp (fun t => iid (err p) n t * f t)

end Ninth.Typical
