import TypicalLimit

/-! With no tolerated failed path the exact capacity is different. For an
interior transition parameter, all finite histories have strictly positive mass. -/
open Seventh.Path Filter Topology
noncomputable section
namespace Ninth.Typical

variable {p P Q v : ℝ} {n : ℕ}

theorem path_pos (hp : 0 < p) (hP : p < 1) (a : Word n) : 0 < fullWeight p p n a := by
  have h (m : ℕ) (b : Bool) (u : Tail m) : 0 < weight p p m b u := by
    induction m generalizing b with
    | zero => exact zero_lt_one
    | succ m ih =>
      rw [weight]
      apply mul_pos _ (ih _ _)
      unfold transition; split_ifs <;> linarith
  exact mul_pos (by norm_num) (h _ _ _)

theorem no_failure (hp : 0 < p) (hP : p < 1) (s : Finset (Word n)) :
    1 ≤ mass p s ↔ s = Finset.univ := by
  constructor
  · intro hs
    by_contra hn
    have hn' : (sᶜ).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (fun h => hn ((Finset.compl_eq_empty_iff s).mp h))
    have lt : 0 < mass p sᶜ := Finset.sum_pos (fun a _ => path_pos hp hP a) hn'
    have e : mass p s + mass p sᶜ = 1 :=
      (Finset.sum_add_sum_compl s (fullWeight p p n)).trans (total_mass p n)
    linarith
  · rintro rfl; exact (total_mass p n).symm.le

theorem extrema (m : ℕ) :
    hi (Finset.univ : Finset (Word m)) = m+1 ∧
    lo (Finset.univ : Finset (Word m)) = 0 := by
  have e (b : Bool) : plus m b (fun _ => b) = if b then m+1 else 0 := by
    induction m with
    | zero => simp [plus]
    | succ m ih =>
      rw [plus]
      change (if b then 1 else 0) + plus m b (fun _ => b) = _
      rw [ih]; split <;> omega
  let a : Word m := (true,fun _ => true)
  let b : Word m := (false,fun _ => false)
  constructor
  · refine le_antisymm (endpoints Finset.univ_nonempty).2 ?_
    have ea : count a = m+1 := e true
    rw [← ea]
    exact hi_ge (Finset.mem_univ a)
  · refine Nat.eq_zero_of_le_zero ?_
    have eb : count b = 0 := e false
    rw [lo,dite_eq_left Finset.univ_nonempty,← eb]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem exact_full (P Q v : ℝ) (hp : 0 < p) (hP : p < 1) (m : ℕ) :
    optimum P Q v p 0 m = (P*v)^(m+1) := by
  have h := (optimum_spec P Q v p (le_refl 0) m).1
  rw [sub_zero] at h
  rw [optimum,cap,(no_failure hp hP _).mp h,(extrema m).1,(extrema m).2]
  simp [mul_pow]

theorem full_root (hQ : 0 < Q) (hP : Q ≤ P) (hv : 1 ≤ v) (hp : 0 < p) (hP' : p < 1)
    (m : ℕ) : optimum P Q v p 0 m ^ (1/((m:ℝ)+1)) = P*v := by
  have h := hQ.trans_le hP
  have k := zero_lt_one.trans_le hv
  rw [exact_full _ _ _ hp hP',← Nat.cast_one (R := ℝ),← Nat.cast_add,
      Nat.cast_one,one_div,Real.pow_rpow_inv_natCast (by positivity) (by omega)]

end Ninth.Typical

