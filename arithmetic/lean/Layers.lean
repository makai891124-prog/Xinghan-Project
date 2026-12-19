import Voltage
open Finset
namespace Xinghan.Voltage
variable {V I : Type*} {R : Finset I} {x y : I → V} {s t : V} {C : ℚ}

/-- Lower one voltage level at a time. No flow theorem, connectivity, or
nonzero pin on each edge is assumed. -/
theorem layers (h : robust R x y s t C) (hc : 0 ≤ C) (S : Finset ℚ)
    (f : V → ℚ) (z : ℚ) (hz : f s = z) (ht : f t = 0)
    (hn : 0 ≤ z) (hm : ∀ a ∈ S, a ≤ z)
    (hf : ∀ v, f v = 0 ∨ f v ∈ S) :
    C*z^2 ≤ S.card*diss R x y f := by
  induction S using Finset.strongInductionOn generalizing f z with
  | _ S ih =>
    have hp : 0 ≤ diss R x y f := sum_nonneg fun _ _ => sq_nonneg _
    rcases hn.eq_or_lt with h0|h0
    · rw [← h0]
      simpa using (mul_nonneg (Nat.cast_nonneg (α:=ℚ) S.card) hp)
    have hmem : z ∈ S := hz ▸ (hf s).resolve_left (by rw [hz]; exact h0.ne')
    let T := S.erase z
    let B := insert (0:ℚ) T
    have hb : B.Nonempty := ⟨0,mem_insert_self _ _⟩
    let u := B.max' hb
    have hu : u ∈ B := max'_mem B hb
    have hu0 : 0 ≤ u := le_max' B 0 (mem_insert_self _ _)
    have hu1 : u < z := by
      rcases mem_insert.mp hu with a|a
      · exact a ▸ h0
      obtain ⟨ne,hb'⟩ := mem_erase.mp a
      exact lt_of_le_of_ne (hm _ hb') ne
    have aux (v : V) : f v ≤ u ∨ f v = z := by
      by_cases e : f v = z
      · exact Or.inr e
      left
      rcases hf v with hv|hv
      · exact hv.symm ▸ hu0
      exact le_max' B _ (mem_insert_of_mem (mem_erase.mpr ⟨e,hv⟩))
    have hlo : C*u^2 ≤ T.card*diss R x y (fun v => min (f v) u) := by
      apply ih T (erase_ssubset hmem) _ _ (by rw [hz,min_eq_right hu1.le])
        (by rw [ht,min_eq_left hu0]) hu0 (fun b h => le_max' B _ (mem_insert_of_mem h))
      intro v
      rcases le_total u (f v) with hv|hv
      · rw [min_eq_right hv]; exact mem_insert.mp hu
      rw [min_eq_left hv]
      exact (hf v).imp_right (fun hv' => mem_erase.mpr ⟨(hv.trans_lt hu1).ne,hv'⟩)
    have hstep := energy_step h hz ht hu1 hu0 (fun i _ => aux (x i)) (fun i _ => aux (y i))
    have he := combine hc (Nat.cast_nonneg T.card) hstep
      (sum_nonneg fun _ _ => sq_nonneg _) hlo
    rwa [show (T.card : ℚ) + 1 = S.card by
      exact_mod_cast card_erase_add_one hmem] at he

theorem clamp (a b : ℚ) :
    (min 1 (max 0 a) - min 1 (max 0 b))^2 ≤ (a-b)^2 := by
  rw [sq_le_sq,abs_le]
  have h := le_abs_self (a-b)
  have g := neg_le_abs (a-b)
  constructor <;> simp only [min_def,max_def] <;> split_ifs <;> linarith

theorem bound [Fintype V] (h : robust R x y s t C) (hc : 0 ≤ C)
    (f : V → ℚ) (hs : f s = 1) (ht : f t = 0) :
    C ≤ ((Fintype.card V:ℚ)-1)*diss R x y f := by
  classical
  let g := fun v => min 1 (max 0 (f v))
  have gs : g s = 1 := by simp [g,hs]
  have gt : g t = 0 := by simp [g,ht]
  let S := univ.image g
  have hS : (0:ℚ) ∈ S := mem_image.mpr ⟨t,mem_univ _,gt⟩
  have h₁ : C*1^2 ≤ (S.erase 0).card*diss R x y g := by
    apply layers h hc _ _ _ gs gt zero_le_one
    · intro a ha
      obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_erase.mp ha).2
      exact min_le_left _ _
    · intro v
      by_cases hg : g v = 0
      · exact Or.inl hg
      exact Or.inr (mem_erase.mpr ⟨hg,mem_image_of_mem _ (mem_univ _)⟩)
  norm_num at h₁
  have he : ((S.erase 0).card:ℚ)+1 ≤ Fintype.card V := by
    exact_mod_cast (card_erase_add_one hS).le.trans (card_image_le.trans (card_univ.le))
  refine h₁.trans (mul_le_mul (by linarith) ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by linarith))
  exact sum_le_sum fun i _ => clamp _ _
end Xinghan.Voltage
