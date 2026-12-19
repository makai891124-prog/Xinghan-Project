import SplitGate
open Finset
namespace Xinghan.Triples
open Parity Mixed Voltage
variable {N j : ℕ} {ι : Type} [Fintype ι] {w : ℕ →₀ ℚ}

/-- Different blocks may share axes, but may not spend a prime observation twice. -/
structure Pack (N j : ℕ) (ι : Type) where
  p : ι × Fin 4 → ℕ
  live : ∀ i k, p (i,k) ∈ activeRows N j
  inj : Function.Injective p
  ab : ∀ i, apart N (lab N (p (i,0))) (lab N (p (i,1)))
  abc : ∀ i, apart N (lab N (p (i,0)) ∪ lab N (p (i,1))) (lab N (p (i,2)))
  joint : ∀ i, lab N (p (i,3)) =
    lab N (p (i,0)) ∪ lab N (p (i,1)) ∪ lab N (p (i,2))

theorem four {a b c d : ℚ} (h : a+b+c-d = 2) : 1 ≤ a^2 + (b^2 + (c^2 + (d^2 + 0))) := by
  nlinarith [sq_nonneg (2*a-1),sq_nonneg (2*b-1),sq_nonneg (2*c-1),sq_nonneg (2*d+1)]

omit [Fintype ι] in
theorem block (D : Pack N j ι) (hw : allowed N w) (i : ι) :
    1 ≤ ∑ k : Fin 4, (residual N w (D.p (i,k)))^2 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  apply four
  change residual N w (D.p (i,0)) + residual N w (D.p (i,1)) +
    residual N w (D.p (i,2)) - residual N w (D.p (i,3)) = 2
  rw [raw_value (D.live i 0) hw,raw_value (D.live i 1) hw,
      raw_value (D.live i 2) hw,raw_value (D.live i 3) hw,D.joint,
      split_eval hw (D.abc i),split_eval hw (D.ab i)]
  ring

theorem pack_bound (D : Pack N j ι) (hw : allowed N w) :
    (Fintype.card ι : ℚ) ≤ energy N (activeRows N j) w := by
  classical
  let S := (univ : Finset ι) ×ˢ (univ : Finset (Fin 4))
  have hs : S.image D.p ⊆ activeRows N j := by
    intro p hp
    obtain ⟨⟨i,k⟩,_,rfl⟩ := mem_image.mp hp
    exact D.live i k
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun p => (residual N w p)^2)
    hs (fun _ _ _ => sq_nonneg _))
  rw [sum_image D.inj.injOn]
  unfold S
  rw [sum_product]
  exact le_trans (by simp) (sum_le_sum (s := univ) (fun i _ => block D hw i))

theorem exclude (K : ℕ) (h : ∀ n : ℕ, K ≤ n → 4 ∣ n → LocalGRH n →
    Nonempty (Pack n 3 (Fin 2))) : ¬Prepared := by
  rw [jointReduction]
  intro g
  obtain ⟨m,hm,hk,hn,h4,hsize,hg,hf,hr⟩ := g 3 le_rfl K
  obtain ⟨D⟩ := h _ hk h4 hg
  apply (obstruction_iff (2*m) 3 (by omega)).mp _ hr
  apply (complete _ _ (by omega)).mpr
  intro w hw
  simpa using pack_bound D hw
end Xinghan.Triples
