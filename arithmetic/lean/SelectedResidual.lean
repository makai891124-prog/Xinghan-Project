import EightWindow
namespace Xinghan.Eight
open Finset
variable {I : Finset ℕ} {N j : ℕ}

private def variation (N : ℕ) : Submodule ℚ (ℕ →₀ ℚ) where
  carrier := {v | ∀ d, (d = 1 ∨ ¬priced N d) → v d = 0}
  zero_mem' := by intro d _; rfl
  add_mem' := by
    intro v w hv hw d hd
    rw [Finsupp.add_apply, hv d hd, hw d hd, add_zero]
  smul_mem' := by
    intro c v hv d hd
    rw [Finsupp.smul_apply, hv d hd, smul_zero]

private def onRows (N : ℕ) (I : Finset ℕ) : (ℕ →₀ ℚ) →ₗ[ℚ] (↥I → ℚ) where
  toFun w p := residual N w p.val
  map_add' v w := by ext; simp [residual,sum_add_distrib]
  map_smul' c w := by ext; simp [residual,mul_sum]

theorem optimal_rows (hN : 0 < N) (sub : I ⊆ activeRows N j) :
    ∃ w, allowed N w ∧ ∀ v, allowed N v →
    ∑ p ∈ I, residual N w p * (residual N v p - 1) = 0 := by
  let A := onRows N I
  obtain ⟨x,hx,ho⟩ := rationalResidual ((variation N).map A) 1
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hx
  let e : ℕ →₀ ℚ := Finsupp.single 1 1
  have he : A e = 1 := by
    funext p
    have hz := activeNZ N j p.val (sub p.property)
    change (∑ d ∈ (N-p.val).divisors, e d) = (1 : ℚ)
    simp [e,Finsupp.single_apply,hz]
  refine ⟨e+u,addUnit N hN u hu,?_⟩
  intro v hv
  have hd := ho (A (v-e)) (Submodule.mem_map.mpr ⟨_,subtractUnit N v hv,rfl⟩)
  rw [← he, ← map_add, map_sub,he] at hd
  rw [sum_subtype I (fun p => Iff.rfl)]
  exact hd

theorem selected_minimum (hn : 0 < N) (sub : I ⊆ activeRows N j)
    (safe : ∀ w, allowed N w → 2 ≤ energy N I w) : 8 ≤ I.card := by
  obtain ⟨w,hw,k⟩ := optimal_rows hn sub
  let z := fun p => if p ∈ I then residual N w p else 0
  have hd : admissibleDual N j z := by
    intro v hv
    change (∑ p ∈ activeRows N j, z p * (residual N v p - 1)) = 0
    rw [← sum_subset sub (fun p _ ho => by simp [z,ho])]
    exact Eq.trans (sum_congr rfl fun p hp => by simp [z,hp]) (k v hv)
  have m : mass N j z = ∑ p ∈ I, residual N w p := by
    unfold mass
    rw [← sum_subset sub (fun p _ ho => by simp [z,ho])]
    exact sum_congr rfl fun p hp => by simp [z,hp]
  have e : power N j z = energy N I w := by
    unfold power
    rw [← sum_subset sub (fun p _ ho => by simp [z,ho])]
    change _ = ∑ p ∈ I, (residual N w p)^2
    exact sum_congr rfl fun p hp => by simp [z,hp]
  have eq : mass N j z = energy N I w := by
    have d := k w hw
    simp only [mul_sub,mul_one,← sq,sum_sub_distrib] at d
    rw [m]
    exact (sub_eq_zero.mp d).symm
  have lo := safe w hw
  have lt := support_minimum hn ((blind_iff N j hn z).mpr hd)
    (by rw [e];linarith) (by rw [eq,e];nlinarith)
  apply lt.trans
  refine card_le_card (fun p hp => ?_)
  by_contra ho
  exact (mem_filter.mp hp).2 (by simp [z,ho])

theorem seven_fail (hn : 0 < N) (sub : I ⊆ activeRows N j) (size : I.card ≤ 7) :
    ∃ w, allowed N w ∧ energy N I w < 2 := by
  by_contra! h
  have := selected_minimum hn sub h
  omega
end Xinghan.Eight
