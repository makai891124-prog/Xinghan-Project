import Upgrade
namespace Xinghan.Hidden
open Finset

variable {α β ι : Type*} [DecidableEq α]

/-- Simulate a deterministic algorithm on a given label with all replies negative.
On inputs avoiding the simulated probes the algorithm either pays t or reports
the same answer. Only the second case can force mistakes. -/
theorem avoidance (A B : Finset α) (probes : Finset β) (hit : β → Finset α)
    (t cap spent err : ℕ) (ht : probes.card ≤ t)
    (hc : ∀ q ∈ probes, (hit q).card ≤ cap)
    (transcript :
        t * ((A ∪ B) \ probes.biUnion hit).card ≤ spent ∨
        (A \ probes.biUnion hit).card ≤ err ∨ (B \ probes.biUnion hit).card ≤ err) :
    t * min A.card B.card ≤ spent + t*err + t*(t*cap) := by
  let F := probes.biUnion hit
  have hf : F.card ≤ t*cap := by
    refine (card_biUnion_le).trans ?_
    calc
      _ ≤ ∑ _q ∈ probes, cap := sum_le_sum hc
      _ = probes.card * cap := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ht
  have hcut (R : Finset α) : R.card ≤ (R \ F).card + t*cap := by
    have hsub : R ⊆ (R \ F) ∪ F := by
      intro x hx
      simp only [mem_union,mem_sdiff]
      tauto
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hf _))
  have aux (R : Finset α) (hr : min A.card B.card ≤ R.card)
      (h : t*(R \ F).card ≤ spent + t*err) :
      t * min A.card B.card ≤ spent + t*err + t*(t*cap) := by
    have h1 := Nat.mul_le_mul_left t (hr.trans (hcut R))
    rw [Nat.mul_add] at h1
    omega
  rcases transcript with h|h|h
  · apply aux (A ∪ B) ((min_le_left _ _).trans (card_le_card subset_union_left))
    exact h.trans (Nat.le_add_right _ _)
  · apply aux A (min_le_left _ _)
    exact (Nat.mul_le_mul_left t h).trans (Nat.le_add_left _ _)
  · apply aux B (min_le_right _ _)
    exact (Nat.mul_le_mul_left t h).trans (Nat.le_add_left _ _)

theorem total (S : Finset ι) (t : ℕ) (a b spent err cap : ι → ℕ)
    (hs : ∀ i ∈ S, t * min (a i) (b i) ≤ spent i + t*err i + t*(t*cap i)) :
    t * (∑ i ∈ S, min (a i) (b i)) ≤
    (∑ i ∈ S, spent i) + t * (∑ i ∈ S, err i) + t*(t * ∑ i ∈ S, cap i) := by
  have hh := sum_le_sum hs
  simpa only [sum_add_distrib,← mul_sum] using hh

theorem multiples (S : Finset ℕ) (d q N : ℕ) (hd : 0 < d) (hq : 0 < q)
    (h : ∀ n ∈ S, 0 < n ∧ n ≤ N ∧ d*q ∣ n) : S.card ≤ N / (d*q) := by
  let f : ℕ → ℕ := fun n => n / (d*q)
  have hinj : Set.InjOn f S := by
    intro x hx y hy he
    have hx' := Nat.div_mul_cancel (h x hx).2.2
    have hy' := Nat.div_mul_cancel (h y hy).2.2
    exact hx'.symm.trans ((congrArg (fun z => z*(d*q)) he).trans hy')
  have hs : S.image f ⊆ Icc 1 (N/(d*q)) := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨hn₁,hn₂,hn₃⟩ := h n hn
    apply mem_Icc.mpr
    have hp := Nat.le_of_dvd hn₁ hn₃
    exact ⟨(Nat.le_div_iff_mul_le (Nat.mul_pos hd hq)).mpr (by simpa using hp),
      Nat.div_le_div_right hn₂⟩
  have := card_le_card hs
  rw [card_image_of_injOn hinj,Nat.card_Icc] at this
  simpa using this

end Xinghan.Hidden
