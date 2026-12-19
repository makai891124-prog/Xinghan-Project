import SplitGate
open Finset
namespace Xinghan.Pairs
open Parity Mixed Voltage
variable {N j : ℕ} {ι : Type} [Fintype ι] {w : ℕ →₀ ℚ}
structure Pack (N j : ℕ) (ι : Type) where
  p : ι × Fin 3 → ℕ
  live : ∀ i k, p (i,k) ∈ activeRows N j
  inj : Function.Injective p
  ab : ∀ i, apart N (lab N (p (i,0))) (lab N (p (i,1)))
  joint : ∀ i, lab N (p (i,2)) = lab N (p (i,0)) ∪ lab N (p (i,1))

theorem three {a b c : ℚ} (h : a+b-c = 1) : 1/3 ≤ a^2 + (b^2 + (c^2 + 0)) := by
  nlinarith [sq_nonneg (3*a-1),sq_nonneg (3*b-1),sq_nonneg (3*c+1)]

omit [Fintype ι] in
theorem block (D : Pack N j ι) (hw : allowed N w) (i : ι) :
    1/3 ≤ ∑ k : Fin 3, (residual N w (D.p (i,k)))^2 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  apply three
  change residual N w (D.p (i,0)) + residual N w (D.p (i,1)) -
    residual N w (D.p (i,2)) = 1
  rw [raw_value (D.live i 0) hw,raw_value (D.live i 1) hw,
      raw_value (D.live i 2) hw,D.joint,split_eval hw (D.ab i)]
  ring

theorem pack_bound (D : Pack N j ι) (hw : allowed N w) :
    (Fintype.card ι : ℚ) * (1/3) ≤ energy N (activeRows N j) w := by
  classical
  let S := (univ : Finset ι) ×ˢ (univ : Finset (Fin 3))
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

theorem six (D : Pack N j (Fin 6)) (hw : allowed N w) :
    2 ≤ energy N (activeRows N j) w := by
  have h := pack_bound D hw
  norm_num at h
  exact h
end Xinghan.Pairs
