import First
import Integer

/-!
# The two limits for one reuse

The limiting radial function is antipodally symmetric. The triangle
inequality ensures positivity of every quarter-turn average, including
the two normalizing factors for even and odd generations.
-/

open Filter Topology Complex
open Mixing
noncomputable section
namespace Fourth

def Approximates (d : List ℂ → ℝ) (f : Circle → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (x y : ℂ) (r : ℝ) (w : Circle),
    R ≤ r → x - y = (r : ℂ) * (w : ℂ) → |d [x,y] / r - f w| ≤ ε

variable {d : List ℂ → ℝ} {f : Circle → ℝ}

private theorem positive_ray (ha : Approximates d f) (x y : ℂ) (a : ℝ) (w : Circle)
    (hp : 0 < a) (he : x-y = (a : ℂ)*(w : ℂ)) :
    Tendsto (fun t : ℝ => d [(t:ℂ)*x, (t:ℂ)*y] / t) atTop (𝓝 (f w * a)) := by
  have ht : Tendsto (fun t : ℝ => d [(t:ℂ)*x, (t:ℂ)*y] / (t*a))
      atTop (𝓝 (f w)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨R, hR⟩ := ha _ (half_pos hε)
    refine ⟨R/a, fun t ht => ?_⟩
    rw [Real.dist_eq]
    refine (hR _ _ _ _ ((div_le_iff₀ hp).mp ht) ?_).trans_lt (half_lt_self hε)
    rw [← mul_sub, he, ofReal_mul, mul_assoc]
  simpa only [← div_div, div_mul_cancel₀ _ hp.ne'] using ht.mul_const a

theorem Approximates.ray (ha : Approximates d f) (hd : IsFee d)
    (x y : ℂ) (a : ℝ) (w : Circle) (he : x-y = (a : ℂ)*(w : ℂ)) :
    Tendsto (fun t : ℝ => d [(t:ℂ)*x, (t:ℂ)*y] / t) atTop (𝓝 (f w * |a|)) := by
  rcases lt_trichotomy a 0 with hn | rfl | hp
  · rw [abs_of_neg hn]
    have hneg : y-x = ((-a : ℝ):ℂ)*(w:ℂ) := by rw [← neg_sub x, he, ofReal_neg, neg_mul]
    simp_rw [fun t : ℝ => hd.sym ((t:ℂ)*x) ((t:ℂ)*y)]
    exact positive_ray ha y x (-a) w (neg_pos.mpr hn) hneg
  · simp only [ofReal_zero, zero_mul, sub_eq_zero] at he
    subst y
    simp only [hd.diag, zero_div, abs_zero, mul_zero]
    exact tendsto_const_nhds
  · rw [abs_of_pos hp]
    exact positive_ray ha x y a w hp he

theorem Approximates.even (ha : Approximates d f) (hd : IsFee d) (z : Circle) :
    f (-z) = f z := by
  have hp := ha.ray hd z 0 1 z (by simp)
  have hn := ha.ray hd z 0 (-1) (-z) (by simp)
  simpa using tendsto_nhds_unique hn hp

/-- If two perpendicular directions had zero cost, a two-edge path
would give zero cost in every direction. -/
theorem Approximates.quarter_pos (ha : Approximates d f) (hd : IsFee d)
    (hn : ∀ z, 0 ≤ f z) (hp : ∃ z, 0 < f z) (w : Circle) :
    0 < quarter eighth f w := by
  obtain ⟨z, hz⟩ := hp
  let p : ℂ := (z : ℂ) / (w : ℂ)
  let q : ℂ := (p.im : ℂ) * ((w * eighth^2 : Circle) : ℂ)
  have hq : (z : ℂ) - q = (p.re : ℂ) * (w : ℂ) := by
    apply sub_eq_iff_eq_add.mpr
    unfold q
    rw [Circle.coe_mul, eighth_sq, mul_comm (w : ℂ) I, ← mul_assoc,
      ← add_mul, re_add_im, div_mul_cancel₀ _ (Circle.coe_ne_zero w)]
  have h₁ := ha.ray hd z q p.re w hq
  have h₂ := ha.ray hd q 0 p.im (w * eighth^2) (by rw [sub_zero])
  have h₀ := ha.ray hd z 0 1 z (by simp)
  have hb : f z * |1| ≤ f w * |p.re| + f (w * eighth^2) * |p.im| := by
    refine le_of_tendsto_of_tendsto h₀ (h₁.add h₂) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hd.tri _ _ _) ht
  by_contra! h
  unfold quarter at h
  have hw : f w = 0 := by
    linarith [hn w, hn (-w), hn (w*eighth^2), hn (-(w*eighth^2))]
  have hi : f (w*eighth^2) = 0 := by
    linarith [hn w, hn (-w), hn (w*eighth^2), hn (-(w*eighth^2))]
  simp only [hw, hi, zero_mul, zero_add, abs_one, mul_one] at hb
  exact hz.not_ge hb

private theorem scale_stride (ha : Approximates d f) (i : ℕ) (rot : Circle)
    (he : ∀ k w, avg eighth f (2*k+i) w = quarter eighth f (w * rot))
    (x y : ℂ) (r : ℝ) (w : Circle)
    (hr : 0 ≤ r) (hw : x-y = (r:ℂ)*(w:ℂ)) (hd : IsFee d) :
    Tendsto (fun k => evolve (step 1) d (2*k+i) [x,y] / (2*‖step 1‖)^(2*k+i))
      atTop (𝓝 (quarter eighth f (w * rot) * r)) := by
  rcases hr.eq_or_lt with hr | hr
  · subst r
    simp only [ofReal_zero, zero_mul, sub_eq_zero] at hw
    subst y
    simp only [fun n => (hd.evol (step 1) n).diag x, zero_div, mul_zero]
    exact tendsto_const_nhds
  have ht := (averaged_error (u := eighth) ha first_large (polar _ _) x y r w hr hw).comp
    (tendsto_stride i)
  have hs := (ht.add_const (quarter eighth f (w * rot))).mul_const r
  simpa only [Function.comp_def, he, sub_add_cancel, zero_add, ← div_div,
    div_mul_cancel₀ _ hr.ne'] using hs

private theorem price_stride (ha : Approximates d f) (hd : IsFee d)
    (i : ℕ) (rot : Circle)
    (he : ∀ k w, avg eighth f (2*k+i) w = quarter eighth f (w * rot))
    (hq : 0 < quarter eighth f rot) :
    (∀ᶠ k : ℕ in atTop, 0 < evolve (step 1) d (2*k+i) [1,0]) ∧
    ∀ (x y : ℂ) (r : ℝ) (w : Circle), 0 ≤ r → x-y = (r:ℂ)*(w:ℂ) →
      Tendsto (fun k => price (step 1) d (2*k+i) [x,y]) atTop
        (𝓝 (quarter eighth f (w * rot) * r / quarter eighth f rot)) := by
  have h1 := scale_stride ha i rot he 1 0 1 1 zero_le_one (by simp) hd
  simp only [one_mul, mul_one] at h1
  have hv := zero_lt_one.trans first_large
  constructor
  · filter_upwards [h1.eventually (lt_mem_nhds hq)] with k hk
    have hp : 0 < evolve (step 1) d (2*k+i) [1,0] / (2*‖step 1‖)^(2*k+i) := hk
    simpa using (lt_div_iff₀ (by positivity : 0 < (2*‖step 1‖)^(2*k+i))).mp hp
  · intro x y r w hr hw
    have hl := scale_stride ha i rot he x y r w hr hw hd
    exact ((hl.div h1 hq.ne').congr fun k =>
      div_div_div_cancel_right₀ (show (2*‖step 1‖)^(2*k+i) ≠ 0 by positivity) _ _)

private lemma combine_phases {g : ℕ → ℝ} {a b : ℝ}
    (he : Tendsto (fun k => g (2*k+2)) atTop (𝓝 a))
    (ho : Tendsto (fun k => g (2*k+1)) atTop (𝓝 b)) :
    Tendsto (fun k => g (2*k)) atTop (𝓝 a) ∧
    Tendsto (fun k => g (2*k+1)) atTop (𝓝 b) ∧
    ∀ c, Tendsto g atTop (𝓝 c) ↔ a = c ∧ b = c := by
  refine ⟨(tendsto_add_atTop_iff_nat 1).mp ?_, ho, ?_⟩
  · simpa only [Nat.mul_succ] using he
  · intro c
    have ho' : Tendsto (fun k => g (2*k+3)) atTop (𝓝 b) := by
      simpa only [Function.comp_def, Nat.mul_succ] using ho.comp (tendsto_add_atTop_nat 1)
    rw [parity_tendsto]
    exact ⟨fun h => ⟨tendsto_nhds_unique he h.1, tendsto_nhds_unique ho' h.2⟩,
      fun h => ⟨h.1 ▸ he, h.2 ▸ ho'⟩⟩

private lemma price_unround (d : List ℂ → ℝ) (xs : List ℂ) (h : ∀ z ∈ xs, Grid z) (n : ℕ) :
    price (step 1) (rounded d) n xs = price (step 1) d n xs := by
  simp only [price, unround 1 d n _ h, unround 1 d n _ unit_grid]

/-- The full one-reuse pair classification. Either phase can be
non-Euclidean. The phases may agree, and then the price converges. -/
theorem Seed.two_limits (hd : Seed d) :
    ∃ f : Circle → ℝ, Continuous f ∧ (∀ z, 0 ≤ f z) ∧
      Approximates (rounded d) f ∧ (∀ z, f (-z) = f z) ∧
      (∀ z, 0 < quarter eighth f z) ∧
      (∀ᶠ n : ℕ in atTop, 0 < evolve (step 1) d n [1,0]) ∧
      ∀ x y, Grid x → Grid y → ∀ (r : ℝ) (w : Circle), 0 ≤ r → x-y = (r:ℂ)*(w:ℂ) →
        Tendsto (fun k => price (step 1) d (2*k) [x,y]) atTop
          (𝓝 (quarter eighth f w * r / quarter eighth f 1)) ∧
        Tendsto (fun k => price (step 1) d (2*k+1) [x,y]) atTop
          (𝓝 (quarter eighth f (w*eighth) * r / quarter eighth f eighth)) ∧
        ∀ c, Tendsto (fun n => price (step 1) d n [x,y]) atTop (𝓝 c) ↔
          quarter eighth f w * r / quarter eighth f 1 = c ∧
          quarter eighth f (w*eighth) * r / quarter eighth f eighth = c := by
  obtain ⟨f, hf, hn, hp, ha⟩ := hd.profile
  change Approximates (rounded d) f at ha
  have hg : IsFee (rounded d) := hd.fee.pull snap
  have hsym := ha.even hg
  have hq := ha.quarter_pos hg hn hp
  have hcycle := parity eighth_four f hsym
  obtain ⟨pev, hev⟩ := price_stride ha hg 2 1
    (fun k w => by rw [mul_one]; exact (hcycle k w).1) (hq 1)
  obtain ⟨pod, hod⟩ := price_stride ha hg 1 eighth (fun k w => (hcycle k w).2) (hq eighth)
  simp only [fun n => unround 1 d n _ unit_grid] at pev pod
  refine ⟨f, hf, hn, ha, hsym, hq, ?_, ?_⟩
  · obtain ⟨E, hE⟩ := eventually_atTop.mp pev
    obtain ⟨O, hO⟩ := eventually_atTop.mp pod
    refine eventually_atTop.mpr ⟨2 * max E O + 2, fun n hn' => ?_⟩
    obtain ⟨k, h, hk | hk⟩ : ∃ k, max E O ≤ k ∧ (n = 2*k+2 ∨ n = 2*k+1) :=
      ⟨(n-1)/2, by omega⟩
    · exact hk.symm ▸ hE k (by omega)
    · exact hk.symm ▸ hO k (by omega)
  · intro x y hx hy r w hr hw
    have he := hev x y r w hr hw
    rw [mul_one] at he
    have ho := hod x y r w hr hw
    have hgrid : ∀ z ∈ [x,y], Grid z := by simp [hx,hy]
    simp only [price_unround d _ hgrid] at he ho
    exact combine_phases (g := fun n => price (step 1) d n [x,y]) he ho

/-- Assign an arbitrary direction at the origin, where its coefficient is zero. -/
def rayDir (v : ℂ) : Circle := if hv : v = 0 then 1 else unitDir v hv

theorem rayDir_polar (v : ℂ) : v = (‖v‖ : ℂ) * (rayDir v : ℂ) := by
  by_cases hv : v = 0
  · simp [hv]
  · simpa [rayDir, hv] using (polar v hv).symm

/-- The calibrated two-point cost in a fixed parity class. -/
def phaseCost (f : Circle → ℝ) (rot : Circle) (x y : ℂ) :=
  quarter eighth f (rayDir (x-y) * rot) * ‖x-y‖ / quarter eighth f rot

theorem phaseCost_ray (f : Circle → ℝ) (rot : Circle) (x y : ℂ)
    (r : ℝ) (w : Circle) (hr : 0 ≤ r) (hw : x-y = (r:ℂ)*(w:ℂ)) :
    phaseCost f rot x y = quarter eighth f (w * rot) * r / quarter eighth f rot := by
  have hn : ‖x-y‖ = r := by simp [hw, abs_of_nonneg hr]
  unfold phaseCost
  rw [hn]
  rcases hr.eq_or_lt with hr | hr
  · simp [← hr]
  · have hp := rayDir_polar (x-y)
    rw [hn] at hp
    have he : rayDir (x-y) = w :=
      Circle.ext (mul_left_cancel₀ (show (r:ℂ) ≠ 0 by simp [hr.ne']) (hp.symm.trans hw))
    rw [he]

theorem phaseCost_segment (f : Circle → ℝ) (rot : Circle) (a p b : ℂ)
    (hp : p ∈ segment ℝ a b) :
    phaseCost f rot a p + phaseCost f rot p b = phaseCost f rot a b := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp
  have hst' : (s:ℂ) + t = 1 := by exact_mod_cast hst
  let w := rayDir (a-b)
  have h₁ : a - (s • a + t • b) = ((t * ‖a-b‖ : ℝ):ℂ) * (w:ℂ) := by
    rw [real_smul, real_smul, ofReal_mul, mul_assoc, ← rayDir_polar]
    linear_combination -a * hst'
  have h₂ : s • a + t • b - b = ((s * ‖a-b‖ : ℝ):ℂ) * (w:ℂ) := by
    rw [real_smul, real_smul, ofReal_mul, mul_assoc, ← rayDir_polar]
    linear_combination b * hst'
  rw [phaseCost_ray _ _ _ _ _ _ (mul_nonneg ht (norm_nonneg _)) h₁,
    phaseCost_ray _ _ _ _ _ _ (mul_nonneg hs (norm_nonneg _)) h₂,
    ← add_div, ← mul_add, ← add_mul, add_comm t s, hst, one_mul]
  rfl

private theorem hull_stride (ha : Approximates (rounded d) f) (hd : Seed d)
    (i : ℕ) (rot : Circle)
    (he : ∀ k w, avg eighth f (2*k+i) w = quarter eighth f (w * rot))
    (hq : 0 < quarter eighth f rot) (xs : List ℂ) (hx : ∀ z ∈ xs, Grid z) :
    Tendsto (fun k => price (step 1) d (2*k+i) xs) atTop
      (𝓝 (hullCost (phaseCost f rot) xs)) := by
  have hg : IsFee (rounded d) := hd.fee.pull snap
  have hp := (price_stride ha hg i rot he hq).2
  have ht := tendsto_hull_cost (D := phaseCost f rot) (fun k => hg.priced (step 1) (2*k+i))
    (fun x y => hp x y ‖x-y‖ (rayDir (x-y)) (norm_nonneg _) (rayDir_polar _))
    (phaseCost_segment f rot) xs
  simpa only [price_unround d xs hx] using ht

/-- One reuse, all finite configurations. The even and odd subsequences each
converge to half a boundary cost. The entire sequence has a limit precisely
when the two boundary costs agree for that configuration. -/
theorem Seed.hull_two_limits (hd : Seed d) :
    ∃ f : Circle → ℝ, Continuous f ∧ (∀ z, 0 ≤ f z) ∧
      Approximates (rounded d) f ∧ (∀ z, f (-z) = f z) ∧
      (∀ z, 0 < quarter eighth f z) ∧
      (∀ᶠ n : ℕ in atTop, 0 < evolve (step 1) d n [1,0]) ∧
      ∀ xs : List ℂ, (∀ z ∈ xs, Grid z) →
        Tendsto (fun k => price (step 1) d (2*k) xs) atTop
          (𝓝 (hullCost (phaseCost f 1) xs)) ∧
        Tendsto (fun k => price (step 1) d (2*k+1) xs) atTop
          (𝓝 (hullCost (phaseCost f eighth) xs)) ∧
        ∀ c, Tendsto (fun n => price (step 1) d n xs) atTop (𝓝 c) ↔
          hullCost (phaseCost f 1) xs = c ∧ hullCost (phaseCost f eighth) xs = c := by
  obtain ⟨f, hf, hn, ha, hsym, hq, hev, _⟩ := hd.two_limits
  refine ⟨f, hf, hn, ha, hsym, hq, hev, fun xs hx => ?_⟩
  have hcycle := parity eighth_four f hsym
  exact combine_phases (g := fun n => price (step 1) d n xs)
    (hull_stride ha hd 2 1 (fun k w => by rw [mul_one]; exact (hcycle k w).1)
      (hq 1) xs hx)
    (hull_stride ha hd 1 eighth (fun k w => (hcycle k w).2) (hq eighth) xs hx)

section IntegerRecurrence

variable {D : List Site → ℝ}

/-- The two-phase classification stated entirely in terms of the integer
substitution tree at the input and the calibrated boundary costs at the output. -/
theorem Admissible.hull_two_limits (hd : Admissible D) :
    ∃ f : Circle → ℝ, Continuous f ∧ (∀ z, 0 ≤ f z) ∧
      Approximates (rounded (liftFee D)) f ∧ (∀ z, f (-z) = f z) ∧
      (∀ z, 0 < quarter eighth f z) ∧
      (∀ᶠ n : ℕ in atTop, 0 < tree 1 D n reference) ∧
      ∀ xs : List Site,
        Tendsto (fun k => tree 1 D (2*k) xs / tree 1 D (2*k) reference) atTop
          (𝓝 (hullCost (phaseCost f 1) (xs.map embed))) ∧
        Tendsto (fun k => tree 1 D (2*k+1) xs / tree 1 D (2*k+1) reference) atTop
          (𝓝 (hullCost (phaseCost f eighth) (xs.map embed))) ∧
        ∀ c, Tendsto (fun n => tree 1 D n xs / tree 1 D n reference) atTop (𝓝 c) ↔
          hullCost (phaseCost f 1) (xs.map embed) = c ∧
          hullCost (phaseCost f eighth) (xs.map embed) = c := by
  obtain ⟨f, hf, hn, ha, hsym, hq, hev, h⟩ := hd.seed.hull_two_limits
  simp only [tree_eq, refmap]
  refine ⟨f, hf, hn, ha, hsym, hq, hev, fun xs => h (xs.map embed) ?_⟩
  intro z hz
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
  exact emb_grd x

private lemma zero_step (D : List Site → ℝ) (n : ℕ) (xs : List Site) :
    tree 0 D (n+1) xs =
      tree 0 D n (xs.map turn) + tree 0 D n (xs.map fun z => -turn z) := by
  have hp : plus 0 = turn := by funext z; simp [plus]
  have hm : minus 0 = fun z => -turn z := by funext z; simp [minus]
  rw [tree, hp, hm]

/-- With no direct reuse the only orientations are opposite quarter turns.
The raw values are meaningful even when the reference price vanishes. -/
theorem zero_lists (D : List Site → ℝ) (k : ℕ) :
    (∀ xs, tree 0 D (2*k+1) xs =
      4^k * (D (xs.map turn) + D (xs.map fun z => -turn z))) ∧
    (∀ xs, tree 0 D (2*k+2) xs =
      2 * 4^k * (D xs + D (xs.map fun z => -z))) := by
  have a : turn ∘ turn = fun z => -z := by
    funext z; cases z; simp [turn]
  have b : (fun z => -turn z) ∘ turn = id := by
    funext z; cases z; simp [turn]
  have c : turn ∘ (fun z => -turn z) = id := by
    funext z; cases z; simp [turn]
  have e : (fun z => -turn z) ∘ (fun z => -turn z) = fun z => -z := by
    funext z; cases z; simp [turn]
  have advance (j : ℕ)
      (ho : ∀ xs, tree 0 D (2*j+1) xs =
        4^j * (D (xs.map turn) + D (xs.map fun z => -turn z))) (xs : List Site) :
      tree 0 D (2*j+2) xs = 2 * 4^j * (D xs + D (xs.map fun z => -z)) := by
    rw [zero_step, ho, ho]
    simp only [List.map_map, a, b, c, e, List.map_id]
    ring
  induction k with
  | zero =>
    have ho : ∀ xs, tree 0 D (2*0+1) xs =
        4^0 * (D (xs.map turn) + D (xs.map fun z => -turn z)) := by
      intro xs
      rw [zero_step, pow_zero, one_mul]
      rfl
    exact ⟨ho, advance 0 ho⟩
  | succ k ih =>
    have hcomp : (fun z => -z) ∘ (fun z => -turn z) = turn := by
      funext z; simp
    have ho : ∀ xs, tree 0 D (2*(k+1)+1) xs =
        4^(k+1) * (D (xs.map turn) + D (xs.map fun z => -turn z)) := by
      intro xs
      rw [Nat.mul_succ, zero_step, ih.2, ih.2, pow_succ]
      simp only [List.map_map, hcomp]
      change 2 * 4^k * (D (xs.map turn) + D (xs.map fun z => -turn z)) +
        2 * 4^k * (D (xs.map fun z => -turn z) + D (xs.map turn)) = _
      ring
    exact ⟨ho, advance _ ho⟩

end IntegerRecurrence

end Fourth
