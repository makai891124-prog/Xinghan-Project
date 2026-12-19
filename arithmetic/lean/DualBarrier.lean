import Reduction

namespace Xinghan

def activeRows (N j : ℕ) := (windows N j).filter (fun p => small N (N-p) ≠ ∅)

def admissibleDual (N j : ℕ) (z : ℕ → ℚ) : Prop :=
  ∀ w : ℕ →₀ ℚ, allowed N w →
    (∑ p ∈ activeRows N j, z p * ((∑ d ∈ (N-p).divisors, w d) - 1)) = 0

def dualScore (N j : ℕ) (z : ℕ → ℚ) := ∑ p ∈ activeRows N j, (2*z p - (z p)^2)

set_option maxHeartbeats 500000 in
/-- Every affine family over the rationals has a residual orthogonal to
its direction space. There is no passage to real coefficients. -/
theorem rationalResidual {ι : Type} [Fintype ι]
    (V : Submodule ℚ (ι → ℚ)) (a : ι → ℚ) :
    ∃ x ∈ V, ∀ v ∈ V, (a + x) ⬝ᵥ v = 0 := by
  let B : LinearMap.BilinForm ℚ (ι → ℚ) := dotProductBilin ℚ ℚ
  have hr : B.IsRefl := by
    intro u v h
    change v ⬝ᵥ u = 0
    rw [dotProduct_comm]
    exact h
  have hd : Disjoint V (B.orthogonal V) := by
    rw [disjoint_iff_inf_le]
    intro u hu
    obtain ⟨h₁,h₂⟩ := Submodule.mem_inf.mp hu
    exact dotProduct_self_eq_zero.mp (h₂ u h₁)
  have hc : IsCompl V (B.orthogonal V) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hr
      (B.nondegenerate_restrict_of_disjoint_orthogonal hr hd)
  have h : a ∈ V ⊔ B.orthogonal V := by rw [hc.sup_eq_top]; trivial
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h
  refine ⟨-x,V.neg_mem hx,?_⟩
  intro v hv
  rw [show x + y + -x = y by abel, dotProduct_comm]
  exact hy v hv

def priced (N d : ℕ) := d^2 ≤ N ∧ Squarefree d ∧ ∀ r ∈ d.primeFactors, r^3 ≤ N

private def moves (N : ℕ) : Submodule ℚ (ℕ →₀ ℚ) where
  carrier := {v | ∀ d, (d = 1 ∨ ¬priced N d) → v d = 0}
  zero_mem' := by intro d _; rfl
  add_mem' := by
    intro v w hv hw d hd
    rw [Finsupp.add_apply, hv d hd, hw d hd, add_zero]
  smul_mem' := by
    intro c v hv d hd
    rw [Finsupp.smul_apply, hv d hd, smul_zero]

theorem subtractUnit (N : ℕ) (w : ℕ →₀ ℚ) (hw : allowed N w) :
    w - Finsupp.single 1 1 ∈ moves N := by
  intro d hd
  rcases hd with rfl | h
  · simp [hw.1]
  · by_cases h1 : d = 1
    · simp [h1,hw.1]
    have hz : w d = 0 := by
      by_contra hw'
      exact h (hw.2 d (Finsupp.mem_support_iff.mpr hw'))
    simp [hz, Ne.symm h1]

theorem addUnit (N : ℕ) (hN : 0 < N) (v : ℕ →₀ ℚ) (hv : v ∈ moves N) :
    allowed N (Finsupp.single 1 1 + v) := by
  constructor
  · simp [hv 1 (Or.inl rfl)]
  intro d hd
  by_cases h1 : d = 1
  · subst d
    simpa using (Nat.one_le_of_lt hN)
  change priced N d
  by_contra h
  apply Finsupp.mem_support_iff.mp hd
  simp [hv d (Or.inr h), Ne.symm h1]

private def readRows (N j : ℕ) : (ℕ →₀ ℚ) →ₗ[ℚ] (↥(activeRows N j) → ℚ) where
  toFun w p := ∑ d ∈ (N-p.val).divisors, w d
  map_add' v w := by ext; simp [Finset.sum_add_distrib]
  map_smul' c w := by ext; simp [Finset.mul_sum]

private theorem readUnit (N j : ℕ) : readRows N j (Finsupp.single 1 1) = 1 := by
  funext p
  have hz : N-p.val ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1).1)
  change (∑ d ∈ (N-p.val).divisors, (Finsupp.single 1 (1:ℚ) : ℕ →₀ ℚ) d) = (1 : ℚ)
  simp [Finsupp.single_apply, hz]

def residual (N : ℕ) (w : ℕ →₀ ℚ) (p : ℕ) : ℚ := ∑ d ∈ (N-p).divisors, w d

/-- A single family of rational weights attains the dual lower bound. -/
theorem optimalResidual (N j : ℕ) (hN : 0 < N) :
    ∃ w, allowed N w ∧ admissibleDual N j (residual N w) := by
  let A := readRows N j
  obtain ⟨x,hx,ho⟩ := rationalResidual ((moves N).map A) 1
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hx
  let e : ℕ →₀ ℚ := Finsupp.single 1 1
  have he : A e = 1 := readUnit N j
  refine ⟨e+u,addUnit N hN u hu,?_⟩
  intro v hv
  have hd := ho (A (v-e)) (Submodule.mem_map.mpr ⟨_,subtractUnit N v hv,rfl⟩)
  rw [← he, ← map_add, map_sub,he] at hd
  rw [Finset.sum_subtype (activeRows N j) (fun p => Iff.rfl)]
  exact hd

theorem dualGap (N j : ℕ) (w : ℕ →₀ ℚ) (hw : allowed N w)
    (z : ℕ → ℚ) (hz : admissibleDual N j z) :
    energy N (activeRows N j) w = dualScore N j z +
      ∑ p ∈ activeRows N j, (residual N w p - z p)^2 := by
  have h : (∑ p ∈ activeRows N j, z p * (residual N w p - 1)) = 0 := hz w hw
  change (∑ p ∈ activeRows N j, (residual N w p)^2) = _
  unfold dualScore
  calc
    _ = (∑ p ∈ activeRows N j, (2*z p - (z p)^2)) +
        (∑ p ∈ activeRows N j, (residual N w p - z p)^2) +
        2 * (∑ p ∈ activeRows N j, z p * (residual N w p - 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = _ := by rw [h, mul_zero, add_zero]

theorem energyCut (N j : ℕ) (w : ℕ →₀ ℚ) (hw : allowed N w) :
    energy N (windows N j) w =
      (((windows N j).filter (fun p => small N (N-p) = ∅)).card : ℚ) +
      energy N (activeRows N j) w := by
  unfold energy activeRows
  rw [← Finset.sum_filter_add_sum_filter_not (windows N j)
    (fun p => small N (N-p) = ∅)]
  congr 1
  calc
    _ = ∑ _p ∈ (windows N j).filter (fun p => small N (N-p) = ∅), (1 : ℚ) := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨h,he⟩ := Finset.mem_filter.mp hp
      have hn := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
      rw [thinRow N _ hn w hw.1 hw.2 (by simp [he]), he]
      simp
    _ = _ := by simp

theorem exactDual (N j : ℕ) (hj : 3 ≤ j) (hN : j^3 < N) (h4 : 4 ∣ N) :
    certificate N j ↔ (∀ p ∈ windows N j, ¬ (N-p).Prime) ∧
      (∀ z : ℕ → ℚ, admissibleDual N j z → dualScore N j z < 2) := by
  constructor
  · intro h
    refine ⟨noPairOfCertificate N j hj hN h4 h,?_⟩
    obtain ⟨w,hw,he⟩ := h
    intro z hz
    rw [energyCut N j w hw, split_cast N j hj hN, dualGap N j w hw z hz] at he
    have ha : (0 : ℚ) ≤ ((windows N j).filter (fun p => (N-p).Prime)).card := by positivity
    have hb : (0 : ℚ) ≤ ∑ p ∈ activeRows N j, (residual N w p - z p)^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [he,ha,hb]
  · rintro ⟨hp,hd⟩
    obtain ⟨w,hw,hz⟩ := optimalResidual N j (by omega)
    have hzero : (windows N j).filter (fun p => (N-p).Prime) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun p h => (Finset.mem_filter.mp h).elim (hp p)
    refine ⟨w,hw,?_⟩
    rw [energyCut N j w hw, split_cast N j hj hN, hzero,
      dualGap N j w hw (residual N w) hz]
    simpa using hd (residual N w) hz

/-- A finite signed arrangement is undetectable exactly when each non-unit
divisor column admitted by the product budget has vanishing signed mass. -/
theorem dualColumns (N j : ℕ) (hN : 0 < N) (z : ℕ → ℚ) :
    admissibleDual N j z ↔ ∀ d : ℕ, d ≠ 1 → priced N d →
      (∑ p ∈ activeRows N j, if d ∣ N-p then z p else 0) = 0 := by
  let e : ℕ →₀ ℚ := Finsupp.single 1 1
  have hunit (p : ℕ) (hp : p ∈ activeRows N j) :
      (∑ d ∈ (N-p).divisors, e d) = 1 := congrFun (readUnit N j) ⟨p,hp⟩
  have hdiv (p : ℕ) (hp : p ∈ activeRows N j) : N-p ≠ 0 :=
    Nat.sub_ne_zero_of_lt (Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
  constructor
  · intro h d hd hr
    let v : ℕ →₀ ℚ := Finsupp.single d 1
    have hv : v ∈ moves N := by
      intro a ha
      have hn : d ≠ a := by rintro rfl; exact ha.elim hd (fun h => h hr)
      simp [v,hn]
    have hh := h (e+v) (addUnit N hN v hv)
    refine Eq.trans (Finset.sum_congr rfl ?_) hh
    intro p hp
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, hunit p hp]
    simp [v, Finsupp.single_apply, Nat.mem_divisors, hdiv p hp]
  · intro h w hw
    let v := w-e
    have hv : v ∈ moves N := subtractUnit N w hw
    have hp (p : ℕ) (hp : p ∈ activeRows N j) :
        z p * ((∑ d ∈ (N-p).divisors, w d) - 1) =
          ∑ d ∈ v.support, (if d ∣ N-p then z p else 0) * v d := by
      have he : (∑ d ∈ (N-p).divisors, w d) - 1 =
          ∑ d ∈ (N-p).divisors, v d := by
        simp only [v,Finsupp.sub_apply, Finset.sum_sub_distrib, hunit p hp]
      rw [he, Finset.mul_sum]
      let D := (N-p).divisors
      have hd : ∑ d ∈ (D ∩ v.support), z p * v d = ∑ d ∈ D, z p * v d := by
        apply Finset.sum_subset Finset.inter_subset_left
        intro d hd hn
        have hz : v d = 0 := by
          by_contra h'
          exact hn (Finset.mem_inter.mpr ⟨hd,Finsupp.mem_support_iff.mpr h'⟩)
        simp [hz]
      rw [← hd,Finset.inter_comm,show v.support ∩ D = v.support.filter (fun d => d ∈ D) by ext; simp, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro d _
      simp [D,Nat.mem_divisors,hdiv p hp,ite_mul]
    rw [Finset.sum_congr rfl hp, Finset.sum_comm]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hg : ¬ (d = 1 ∨ ¬priced N d) := fun hb => Finsupp.mem_support_iff.mp hd (hv d hb)
    obtain ⟨h1, h2⟩ := not_or.mp hg
    rw [← Finset.sum_mul, h d h1 (not_not.mp h2), zero_mul]

/-- Each singleton is reused in two pair constraints. The linear terms
telescope under any permutation, even for repeated prime labels. -/
theorem overlapFloor (n : ℕ) (x : Fin n → ℚ) (σ : Equiv.Perm (Fin n)) :
    (n : ℚ) / 5 ≤ ∑ i, ((1+x i)^2 + (1+x i+x (σ i))^2) := by
  calc
    _ = ∑ i, ((1 : ℚ)/5 + (2/5)*(x i - x (σ i))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Equiv.sum_comp σ x]
      simp
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith only [sq_nonneg (1+x i - 2/5), sq_nonneg (1+x i+x (σ i)+1/5)]

def cycleRows (N j n : ℕ) (a : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (f : Fin 2 × Fin n → ℕ) : Prop :=
  Function.Injective f ∧ (∀ x, f x ∈ windows N j) ∧
    ∀ i, a i ≠ a (σ i) ∧ N < (a i*a (σ i))^2 ∧
      small N (N-f (0,i)) = {a i} ∧ small N (N-f (1,i)) = {a i, a (σ i)}

theorem cycleFloor (N j n : ℕ) (a : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (f : Fin 2 × Fin n → ℕ) (hs : cycleRows N j n a σ f)
    (w : ℕ →₀ ℚ) (hw : allowed N w) :
    (n : ℚ)/5 ≤ energy N (activeRows N j) w := by
  obtain ⟨hi,hm,hpat⟩ := hs
  have hn (x : Fin 2 × Fin n) := Nat.sub_ne_zero_of_lt
    (Finset.mem_range.mp (Finset.mem_filter.mp (hm x)).1)
  have him : Finset.univ.image f ⊆ activeRows N j := by
    intro p hp
    obtain ⟨⟨k,i⟩,_,rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_filter.mpr ⟨hm _,?_⟩
    obtain ⟨_,_,hu,ht⟩ := hpat i
    fin_cases k
    · simp [hu]
    · simp [ht]
  have hrow (i : Fin n) :
      residual N w (f (0,i)) = 1+w (a i) ∧
      residual N w (f (1,i)) = 1+w (a i)+w (a (σ i)) := by
    obtain ⟨hne,hb,hu,ht⟩ := hpat i
    constructor
    · rw [residual, thinRow N _ (hn _) w hw.1 hw.2 (by simp [hu]),hu,Finset.sum_singleton]
    have ht' : ∀ c ∈ small N (N-f (1,i)), ∀ d ∈ small N (N-f (1,i)),
        c ≠ d → N < (c*d)^2 := by
      rw [ht]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      intro c hc d hd hcd
      rcases hc with hc | hc <;> rcases hd with hd | hd <;> subst c <;> subst d
      · contradiction
      · exact hb
      · rw [mul_comm]
        exact hb
      · contradiction
    rw [residual, thinRow N _ (hn _) w hw.1 hw.2 ht',ht,Finset.sum_pair hne,add_assoc]
  change _ ≤ ∑ p ∈ activeRows N j, residual N w p ^ 2
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg him
    (fun p _ _ => sq_nonneg (residual N w p)))
  rw [Finset.sum_image hi.injOn, Fintype.sum_prod_type, Fin.sum_univ_two,
    ← Finset.sum_add_distrib]
  refine (overlapFloor n (fun i => w (a i)) σ).trans_eq (Finset.sum_congr rfl ?_)
  intro i _
  rw [(hrow i).1,(hrow i).2]

theorem cycleObstruct (N j n : ℕ) (a : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (f : Fin 2 × Fin n → ℕ) (hj : 3 ≤ j) (hN : j^3 < N)
    (hn : 10 ≤ n) (hs : cycleRows N j n a σ f) : ¬certificate N j := by
  rintro ⟨w,hw,he⟩
  have ht := cycleFloor N j n a σ f hs w hw
  rw [energyCut N j w hw,split_cast N j hj hN] at he
  have ha : (0 : ℚ) ≤ ((windows N j).filter (fun p => (N-p).Prime)).card := by positivity
  have hb : (10 : ℚ) ≤ n := by exact_mod_cast hn
  linarith only [he,ht,ha,hb]

/-- Both rational optima are attained with exactly equal values. -/
theorem strongDual (N j : ℕ) (hN : 0 < N) :
    ∃ w z, allowed N w ∧ admissibleDual N j z ∧
      energy N (activeRows N j) w = dualScore N j z ∧
      (∀ v, allowed N v → energy N (activeRows N j) w ≤ energy N (activeRows N j) v) ∧
      (∀ y, admissibleDual N j y → dualScore N j y ≤ dualScore N j z) := by
  obtain ⟨w,hw,hz⟩ := optimalResidual N j hN
  have he : energy N (activeRows N j) w = dualScore N j (residual N w) := by
    simpa using dualGap N j w hw (residual N w) hz
  refine ⟨w,residual N w,hw,hz,he,?_,?_⟩
  · intro v hv
    rw [he,dualGap N j v hv (residual N w) hz]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · intro y hy
    rw [← he,dualGap N j w hw y hy]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Xinghan

