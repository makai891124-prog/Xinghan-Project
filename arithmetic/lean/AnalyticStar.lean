import AnalyticSupport
namespace Xinghan.Sharp
open Xinghan.Uniform Finset

variable {N j : ℕ} {T : Finset ℕ} {w : ℕ →₀ ℚ}

def rich (N j : ℕ) (T : Finset ℕ) :=
  ∀ p ∈ T, ∀ q ∈ label N p, 3 ≤ load N (solos N j) q

theorem solo_tangent (hr : rich N j T) (hw : allowed N w) (x : ℚ) :
    6*x*(∑ q ∈ primePool N, load N T q * e w q) ≤
      x^2 * energy N (solos N j) w + 3 * ∑ q ∈ primePool N, (load N T q)^2 := by
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (solo_charge j hw) (sq_nonneg x)) le_rfl)
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  by_cases h : (T.filter fun p => q ∈ label N p).Nonempty
  · obtain ⟨p,hp⟩ := h
    obtain ⟨ht,hq⟩ := mem_filter.mp hp
    have h₁ := hr p ht q hq
    nlinarith only [sq_nonneg (x*e w q-load N T q),
      mul_le_mul_of_nonneg_right h₁ (mul_nonneg (sq_nonneg x) (sq_nonneg (e w q)))]
  · have hm : load N T q = 0 := by simp [load,not_nonempty_iff_eq_empty.mp h]
    rw [hm]
    have hn : 0 ≤ load N (solos N j) q := by unfold load; positivity
    nlinarith only [mul_nonneg (sq_nonneg x) (mul_nonneg hn (sq_nonneg (e w q)))]

theorem tangent {k : ℕ} (ht : pack N j T) (hr : rich N j T)
    (hc : ∀ p ∈ T, (label N p).card = k) (hw : allowed N w) (x : ℚ) :
    6*x*((k:ℚ)-1)*T.card ≤ x^2 * energy N (activeRows N j) w +
      3 * (∑ q ∈ primePool N, (load N T q)^2) + 9*T.card := by
  have hd : Disjoint (solos N j) T := by
    refine disjoint_left.mpr fun p hp hg => ?_
    have he := (ht.2 p hg).1
    rw [(mem_filter.mp hp).2] at he
    omega
  have hs : energy N (solos N j) w + energy N T w ≤ energy N (activeRows N j) w := by
    unfold energy
    rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg
      (union_subset (filter_subset _ _) ht.1) (fun _ _ _ => sq_nonneg _)
  have hp : ∀ p ∈ T, 6*x*((k:ℚ)-1) ≤ (6*x*(∑ q ∈ label N p, e w q)) +
      x^2*(residual N w p)^2 + 9 := by
    intro p hh
    unfold e residual
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,hc _ hh,
      thinRow _ _ (activeNZ _ _ _ (ht.1 hh)) w hw.1 hw.2 (ht.2 _ hh).2]
    change _ ≤ 6*x*((k:ℚ)+∑ q ∈ label N p, w q) +
      x^2*(1+∑ q ∈ label N p,w q)^2 + 9
    nlinarith only [sq_nonneg (x*(1+∑ q ∈ label N p,w q)+3)]
  have hx := sum_le_sum hp
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    sum_const,nsmul_eq_mul,load_sum] at hx
  have hm : (∑ p ∈ T, (residual N w p)^2) = energy N T w := rfl
  rw [hm] at hx
  have hb := mul_le_mul_of_nonneg_left hs (sq_nonneg x)
  linarith only [hx,hb,solo_tangent hr hw x]

theorem degree_bound (N : ℕ) (T : Finset ℕ)
    (hc : ∀ p ∈ T, (label N p).card = 2) (hi : Set.InjOn (label N) (↑T)) :
    (∑ q ∈ primePool N, (load N T q)^2) ≤ (T.card:ℚ)*((T.card:ℚ)+1) := by
  simp_rw [sq]
  rw [← load_sum _ _ (load N T),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (hc p hp)
  rw [he,sum_insert (by simp [hab]),sum_singleton]
  let A := T.filter fun r => a ∈ label N r
  let B := T.filter fun r => b ∈ label N r
  have hu : A ∪ B ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
  have hi' : A ∩ B ⊆ {p} := by
    intro r hr
    obtain ⟨ha,hb⟩ := mem_inter.mp hr
    obtain ⟨hT,ha'⟩ := mem_filter.mp ha
    have hs : label N p ⊆ label N r := by simp [he,insert_subset_iff,ha',(mem_filter.mp hb).2]
    have hpr := eq_of_subset_of_card_le hs (by rw [hc r hT,hc p hp])
    exact mem_singleton.mpr (hi hT hp hpr.symm)
  have hh : A.card + B.card ≤ T.card + 1 := by
    rw [← card_union_add_card_inter]
    exact Nat.add_le_add (card_le_card hu) ((card_le_card hi').trans (by simp))
  unfold load
  exact_mod_cast hh

end Xinghan.Sharp

namespace Xinghan.Sharp
open Xinghan.Uniform Finset
variable {N j : ℕ} {T : Finset ℕ} {w : ℕ →₀ ℚ}

/-- The graph bound is attained on a star with three solo rows
at every vertex if no other constraints are imposed. -/
theorem star_bound (ht : pack N j T) (hr : rich N j T)
    (hc : ∀ p ∈ T, (label N p).card = 2) (hi : Set.InjOn (label N) (↑T))
    (hw : allowed N w) :
    3 * (T.card:ℚ) ≤ ((T.card:ℚ)+4) * energy N (activeRows N j) w := by
  have h := tangent ht hr hc hw ((T.card:ℚ)+4)
  have hh := degree_bound N T hc hi
  norm_num at h
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < T.card+4 by positivity)
  nlinarith only [h,hh]

theorem triple_bound {p : ℕ} (ht : pack N j T) (hr : rich N j T)
    (hp : p ∈ T) (hc : (label N p).card = 3) (hw : allowed N w) :
    2 ≤ energy N (activeRows N j) w := by
  have hs : ({p} : Finset ℕ) ⊆ T := singleton_subset_iff.mpr hp
  have ht' : pack N j {p} := ⟨hs.trans ht.1,fun _ h => ht.2 _ (hs h)⟩
  have hr' : rich N j {p} := fun _ h => hr _ (hs h)
  have hc' : ∀ r ∈ ({p} : Finset ℕ), (label N r).card = 3 := by simpa using hc
  have hd : (∑ q ∈ primePool N, (load N {p} q)^2) ≤ 3 := by
    simp_rw [sq]
    rw [← load_sum _ _ (load N {p}),sum_singleton]
    have h' : (∑ q ∈ label N p, load N {p} q) ≤ ∑ _q ∈ label N p, (1:ℚ) := by
      refine sum_le_sum fun q _ => ?_
      unfold load
      exact_mod_cast (card_filter_le _ _).trans (card_singleton p).le
    simpa [hc] using h'
  have h := tangent ht' hr' hc' hw 3
  norm_num at h
  linarith only [h,hd]

theorem representatives (N : ℕ) (T : Finset ℕ) :
    ∃ U ⊆ T, U.card = (T.image (label N)).card ∧ Set.InjOn (label N) (↑U) := by
  let S := T.image (label N)
  have hd : ∀ A : Finset ℕ, ∃ p : ℕ, A ∈ S → p ∈ T ∧ label N p = A := by
    intro A
    by_cases h : A ∈ S
    · obtain ⟨p,hp,he⟩ := mem_image.mp h
      exact ⟨p,fun _ => ⟨hp,he⟩⟩
    · exact ⟨0,fun ha => (h ha).elim⟩
  choose f hf using hd
  have hi : Set.InjOn f (↑S) := fun A ha B hb e =>
    (hf A ha).2.symm.trans ((congrArg (label N) e).trans (hf B hb).2)
  refine ⟨S.image f,?_,card_image_of_injOn hi,?_⟩
  · intro p hp
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hp
    exact (hf A ha).1
  · intro p hp q hq e'
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hq
    exact congrArg f ((hf A ha).2.symm.trans (e'.trans (hf B hb).2))

theorem eight (ht : pack N j T) (hr : rich N j T)
    (hc : 8 ≤ (T.image (label N)).card) (hw : allowed N w) :
    2 ≤ energy N (activeRows N j) w := by
  by_cases hi : ∃ p ∈ T, (label N p).card = 3
  · obtain ⟨p,hp,hc'⟩ := hi
    exact triple_bound ht hr hp hc' hw
  push Not at hi
  obtain ⟨U,hu,hcard,hf⟩ := representatives N T
  have ht' : pack N j U := ⟨hu.trans ht.1,fun _ h => ht.2 _ (hu h)⟩
  have hr' : rich N j U := fun _ h => hr _ (hu h)
  have hd : ∀ p ∈ U, (label N p).card = 2 := by
    intro p hp
    have hl := (ht'.2 _ hp).1
    have hu' := rank_three ht' hp
    have hn := hi p (hu hp)
    omega
  have hm : (8:ℚ) ≤ U.card := by rw [hcard]; exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < U.card + 4 by positivity)
  linarith only [star_bound ht' hr' hd hf hw,hm]

end Xinghan.Sharp

namespace Xinghan.Sharp
open Xinghan.Uniform Finset

/-- Abstract local energy, without any assertion that the entire prime
window has this shape. z and y are single-label residuals. -/
def localStar (m : ℕ) (z y : ℚ) := 3*z^2+3*m*y^2+m*(z+y-1)^2

theorem star_value (m : ℕ) :
    localStar m ((m:ℚ)/(m+4)) (1/((m:ℚ)+4)) = 3*m/((m:ℚ)+4) := by
  unfold localStar
  have h : (m:ℚ)+4 ≠ 0 := by positivity
  field_simp
  ring

theorem seven : localStar 7 (7/11) (1/11) = 21/11 ∧ localStar 7 (7/11) (1/11) < 2 := by
  norm_num [localStar]

def finite_target (N j : ℕ) : Prop :=
  ∃ T : Finset ℕ, pack N j T ∧ rich N j T ∧
    ((∃ p ∈ T, (label N p).card = 3) ∨ 8 ≤ (T.image (label N)).card)

theorem finite_energy {N j : ℕ} (h : finite_target N j)
    (w : ℕ →₀ ℚ) (hw : allowed N w) : 2 ≤ energy N (activeRows N j) w := by
  obtain ⟨T,ht,hr,hc⟩ := h
  rcases hc with ⟨p,hp,he⟩|hc
  · exact triple_bound ht hr hp he hw
  · exact eight ht hr hc hw

theorem eight_refutation {J j : ℕ} (hj : 3 ≤ j)
    (h : ∀ m : ℕ, 2 < m → J ≤ 2*m → j^3 < 2*m → 4 ∣ 2*m →
      Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m j → finite_target (2*m) j) :
    ¬ Prepared := by
  refine Parity.frontier.mpr ⟨j,hj,J,fun m hm hk hn h4 hs hg => ?_⟩
  by_cases hf : shortFalls m j
  · exact Or.inr ((Parity.complete _ _ (by omega)).mpr (finite_energy (h m hm hk hn h4 hs hg hf)))
  · unfold shortFalls at hf
    push Not at hf
    exact Or.inl hf

end Xinghan.Sharp
