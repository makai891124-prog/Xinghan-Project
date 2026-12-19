import HardCluster

namespace Xinghan.HardCluster
open PrimeStep PeakDescent CutRange Finset Filter
open scoped Classical

/-- All pair differences survive in the selected subfamily.
Repeated selection works for arbitrary finite lists of simultaneous scales. -/
theorem simultaneous (hc : Clusters) (hp : ∀ k, Plenty k)
    (k s : ℕ) (hk : 2 ≤ k) :
    ∃ h q a : ℕ, k ≤ h ∧ 0 < q ∧
    ∀ᶠ X : ℕ in atTop, ∀ (d : ℕ → ℕ), (∀ z < s, 0 < d z) →
      ∀ S : Finset ℕ, S.card = h → (∀ i ∈ S, q ∣ i) →
      (∀ i ∈ S, ∀ z < s, 2*i*d z ≤ X) →
      ∃ T ⊆ S, T.card = k ∧ ∀ z < s, Ladder X a (d z) T := by
  induction s with
  | zero =>
    refine ⟨k,1,0,le_rfl,by decide,Eventually.of_forall ?_⟩
    intro X d _ S hS _ _
    exact ⟨S,Subset.rfl,hS,fun z hz => (Nat.not_lt_zero z hz).elim⟩
  | succ s ih =>
    obtain ⟨h,q,a,hh,hq,ih⟩ := ih
    obtain ⟨h',q',a',hh',hq',f⟩ := hc h (hk.trans hh)
    refine ⟨h',q*q',max a a',hh.trans hh',by positivity,?_⟩
    filter_upwards [ih,f,small_mul (weak_small hp) 2 a',eventually_ge_atTop 3]
      with X ih f hw hx
    intro d hd S hS hmod hsmall
    have E (i) (hi : i ∈ S) : 2*i*d s ≤ X := hsmall i hi s (by omega)
    obtain ⟨U,hU,hu,hj⟩ := f (d s) (hd s (by omega)) S hS
      (fun i hi => dvd_trans (dvd_mul_left _ _) (hmod i hi)) E
    have l := ladder_of_joint hx (fun i hi => E i (hU hi)) hw hj
    obtain ⟨T,hT,ht,g⟩ := ih d (fun z hz => hd z (by omega)) U hu
      (fun i hi => dvd_trans (dvd_mul_right _ _) (hmod i (hU hi)))
      (fun i hi z hz => hsmall i (hU hi) z (by omega))
    refine ⟨T,hT.trans hU,ht,?_⟩
    intro z hz i hi j hj hij
    rcases Nat.lt_succ_iff.mp hz |>.eq_or_lt with e|b
    · subst z
      exact rich_mono (l i (hT hi) j (hT hj) hij) (le_max_right _ _) (by omega)
    · exact rich_mono (g z b i hi j hj hij) (le_max_left _ _) (by omega)

/-- For every fixed number s of inputs there is one absolute dilation
bound, independent of the input values. All roots used are at height <3X. -/
theorem uniform_packet (hc : Clusters) (hp : ∀ k, Plenty k) (s : ℕ) :
    ∃ C a : ℕ, 0 < C ∧
      ∀ᶠ X : ℕ in atTop, ∀ d : ℕ → ℕ, (∀ z < s, 0 < d z ∧ C*d z ≤ X) →
        ∃ t : ℕ, 0 < t ∧ t ≤ C ∧ ∀ z < s, Rich X a (t*d z) := by
  obtain ⟨h,q,a,hh,hq,H⟩ := simultaneous hc hp 2 s le_rfl
  have hp₀ : 0 < h := by omega
  refine ⟨2*(q*h),a,by positivity,?_⟩
  filter_upwards [H] with X g
  intro d hd
  let S := (range h).image (q*·)
  have sc : S.card = h := by
    rw [show S = (range h).image (q*·) by rfl,card_image_of_injective _ (show
      Function.Injective (q*·) from fun _ _ e => Nat.eq_of_mul_eq_mul_left hq e),card_range]
  have sm (i) (hi : i ∈ S) : q ∣ i ∧ i ≤ q*h := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact ⟨dvd_mul_right _ _,Nat.mul_le_mul_left q (mem_range.mp ha).le⟩
  obtain ⟨T,ht,hs,hl⟩ := g d (fun z hz => (hd z hz).1) S sc
    (fun i hi => (sm i hi).1) (fun i hi z hz => (Nat.mul_le_mul_right (d z)
      (Nat.mul_le_mul_left 2 (sm i hi).2)).trans (hd z hz).2)
  obtain ⟨i,j,ne,he⟩ := card_eq_two.mp hs
  subst T
  have out : ∀ x y : ℕ, x ∈ ({i,j} : Finset ℕ) → y ∈ ({i,j} : Finset ℕ) → x < y →
      ∃ t : ℕ, 0 < t ∧ t ≤ 2*(q*h) ∧ ∀ z < s, Rich X a (t*d z) := by
    intro x y hx hy hxy
    have := (sm _ (ht hy)).2
    exact ⟨y-x,by omega,by omega,fun z hz => hl z hz x hx y hy hxy⟩
  rcases lt_or_gt_of_ne ne with b|b
  · exact out i j (by simp) (by simp) b
  · exact out j i (by simp) (by simp) b

theorem uniform_cap (hc : Clusters) (hp : ∀ k, Plenty k) (s : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, 0 < M →
      ∀ d : ℕ → ℕ, (∀ z < s, 0 < d z ∧ d z ≤ M) →
      ∃ t : ℕ, 0 < t ∧ t ≤ C ∧ ∀ z < s, Cap (C*M) (t*d z) := by
  obtain ⟨C,a,hc₀,p⟩ := uniform_packet hc hp s
  obtain ⟨L,hL⟩ := eventually_atTop.1 p
  let B := L+C
  refine ⟨3*B,by unfold B; omega,?_⟩
  intro M hm d hd
  have hB : L+C ≤ B*M := Nat.le_mul_of_pos_right B hm
  obtain ⟨t,ht,htC,hl⟩ := hL (B*M) (by omega) d fun z hz =>
    ⟨(hd z hz).1,Nat.mul_le_mul (show C ≤ B by unfold B; omega) (hd z hz).2⟩
  rw [mul_assoc]
  exact ⟨t,ht,by unfold B; omega,fun z hz => rich_cap (by omega) (hl z hz)⟩

end Xinghan.HardCluster
