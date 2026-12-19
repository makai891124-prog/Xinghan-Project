import LogScale

open Filter Topology

namespace Xinghan.Operational

/-- Only the set of possible observable replies is charged.
All fixed-length binary injections are available, with no extra cost for recoding. -/
def binaryCode (A : Type) (k : ℕ) : Prop := Nonempty (A ↪ (Fin k → Bool))

def bits (n : ℕ) := Nat.clog 2 n

theorem code_iff (A : Type) [Fintype A] (k : ℕ) :
    binaryCode A k ↔ bits (Fintype.card A) ≤ k := by
  rw [binaryCode,Function.Embedding.nonempty_iff_card_le,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,bits,Nat.clog_le_iff_le_pow (by decide)]

theorem block_iff (A : Type) [Fintype A] (k r : ℕ) :
    binaryCode (Fin r → A) k ↔ bits ((Fintype.card A)^r) ≤ k := by
  rw [code_iff,Fintype.card_fun,Fintype.card_fin]

theorem order_of_simulation {A B : Type} [Fintype A] [Fintype B] (f : A ↪ B) :
    bits (Fintype.card A) ≤ bits (Fintype.card B) :=
  Nat.clog_mono_right 2 (Fintype.card_le_of_embedding f)

theorem finite_subadd (n m : ℕ) : bits (n*m) ≤ bits n + bits m := by
  unfold bits
  rw [Nat.clog_le_iff_le_pow (by decide),pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

theorem finite_gap : bits (3*5) = 4 ∧ bits 3 + bits 5 = 5 := by decide

/-- The natural logarithm unit is a choice of numeraire.
The finite prices themselves have not been assumed additive. -/
noncomputable def rate (n r : ℕ) : ℝ :=
  (bits (n^r) : ℝ) * Real.log 2 / r

theorem rounding (n : ℕ) (hn : 0 < n) :
    Real.log n ≤ (bits n : ℝ) * Real.log 2 ∧
    (bits n : ℝ) * Real.log 2 < Real.log n + Real.log 2 := by
  constructor
  · rw [← Real.log_pow,Real.log_le_log_iff (by positivity) (by positivity)]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  · rcases e : bits n with _|k
    · simp only [Nat.cast_zero,zero_mul]
      exact add_pos_of_nonneg_of_pos (Real.log_nonneg (by exact_mod_cast hn))
        (Real.log_pos (by norm_num))
    · have h : k < Nat.clog 2 n := by change k < bits n; rw [e]; omega
      have hlt : (2:ℝ)^k < (n:ℝ) := by
        exact_mod_cast (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp h
      have hh := Real.log_lt_log (by positivity) hlt
      rw [Real.log_pow] at hh
      push_cast
      linarith

/-- For r independent copies, the total rounding overhead is less than one bit. -/
theorem block_bounds (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    Real.log n ≤ rate n r ∧ rate n r < Real.log n + Real.log 2 / r := by
  obtain ⟨hl,hu⟩ := rounding (n^r) (by positivity)
  rw [Nat.cast_pow, Real.log_pow] at hl hu
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  unfold rate
  rw [le_div_iff₀ hr',div_lt_iff₀ hr',add_mul,div_mul_cancel₀ _ hr'.ne']
  rw [mul_comm (Real.log _)]
  exact ⟨hl,hu⟩

theorem block_limit (n : ℕ) (hn : 0 < n) :
    Tendsto (rate n) atTop (𝓝 (Real.log n)) := by
  have h : Tendsto (fun r : ℕ => Real.log n + Real.log 2 / r) atTop (𝓝 (Real.log n)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).const_add (Real.log n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr using (block_bounds n r hn hr).1
  · filter_upwards [eventually_gt_atTop 0] with r hr using (block_bounds n r hn hr).2.le

/-- Both numerical monotonicity and seriality follow for capacity cardinalities
when arbitrarily long independent blocks can be jointly recoded. -/
theorem forced_tariff (c : ℕ → ℝ)
    (h : ∀ n, 0 < n → Tendsto (rate n) atTop (𝓝 (c n))) : Xinghan.Tariff c := by
  have e (n : ℕ) (hn : 0 < n) : c n = Real.log n :=
    tendsto_nhds_unique (h n hn) (block_limit n hn)
  constructor
  · intro a b ha hb
    rw [e a ha,e b (ha.trans_le hb)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hb)
  · intro a b ha hb
    rw [e a ha,e b hb,e _ (by positivity)]
    exact Xinghan.log_tariff.serial a b ha hb
  · simpa using e 2 (by decide)

end Xinghan.Operational

namespace Xinghan.Operational

/-- A single code length can hide differences in capacity. Checking all
block lengths recovers the exact order, including the equality case. -/
theorem ordered_iff (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    m ≤ n ↔ ∀ r, bits (m^r) ≤ bits (n^r) := by
  refine ⟨fun h r => Nat.clog_mono_right 2 (Nat.pow_le_pow_left h _), ?_⟩
  intro h
  have hlog : Real.log m ≤ Real.log n := by
    refine le_of_tendsto_of_tendsto' (block_limit m hm) (block_limit n hn) ?_
    intro r
    unfold rate
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h r)) (Real.log_nonneg (by norm_num)))
      (Nat.cast_nonneg _)
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog

/-- A residue modulo d has d possibilities only under unrestricted input.
Two independently selectable residues per sample yield this sharp test. -/
theorem gate_code (d N : ℕ) (hd : 0 < d) (hN : 0 < N) :
    d^2 ≤ N ↔ ∀ r : ℕ,
      binaryCode (Fin r → Fin d × Fin d) (bits (N^r)) := by
  rw [ordered_iff _ _ (by positivity) hN]
  simp only [block_iff,Fintype.card_prod,Fintype.card_fin,pow_two]

/-- The effective capacity of a correlated pair can be strictly smaller.
Equality of limiting prices detects full *support*, not stochastic independence. -/
theorem rectangular {A B : Type} [DecidableEq A] [DecidableEq B]
    (X : Finset A) (Y : Finset B) (Z : Finset (A × B))
    (hx : X.Nonempty) (hy : Y.Nonempty) (hz : Z.Nonempty) (hs : Z ⊆ X ×ˢ Y) :
    (Tendsto (rate Z.card) atTop (𝓝 (Real.log X.card + Real.log Y.card))) ↔
    Z = X ×ˢ Y := by
  have xp := Finset.card_pos.mpr hx
  have yp := Finset.card_pos.mpr hy
  have zp := Finset.card_pos.mpr hz
  rw [← Xinghan.log_tariff.serial X.card Y.card xp yp]
  change Tendsto (rate Z.card) atTop (𝓝 (Real.log ((X.card * Y.card : ℕ):ℝ))) ↔ _
  rw [← Finset.card_product]
  constructor
  · intro h
    have e := tendsto_nhds_unique (block_limit _ zp) h
    have up := zp.trans_le (Finset.card_le_card hs)
    have eq : (Z.card:ℝ) = ((X ×ˢ Y).card:ℝ) :=
      Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) e
    exact Finset.eq_of_subset_of_card_le hs (by exact_mod_cast eq.symm.le)
  · rintro rfl
    exact block_limit _ zp

/-- A countermodel charging one binary switch for each distinct prime label. -/
def reused (n : ℕ) := n.primeFactors.card

theorem switch_cost (n k : ℕ) :
    binaryCode (↥(n.primeFactors) → Bool) k ↔ reused n ≤ k := by
  rw [code_iff,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    bits,Nat.clog_pow _ _ (by decide)]
  rfl

theorem reuse_union (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    reused (a*b) + (a.primeFactors ∩ b.primeFactors).card = reused a + reused b := by
  unfold reused
  rw [Nat.primeFactors_mul ha.ne' hb.ne']
  exact Finset.card_union_add_card_inter _ _

theorem divisibility_order (a b : ℕ) (hb : 0 < b) (h : a ∣ b) :
    reused a ≤ reused b :=
  Finset.card_le_card (Nat.primeFactors_mono h hb.ne')

theorem labels_counterexample :
    6 < (7:ℕ) ∧ reused 6 > reused 7 ∧ reused (2*2) < reused 2 + reused 2 := by
  decide +kernel

end Xinghan.Operational

namespace Xinghan.Operational

/-- A reply algebra on the *visible* states. Separation is taken after
quotienting out the histories invisible to the primitive observations. -/
structure Replies {A : Type} (P : (A → Bool) → Prop) : Prop where
  top : P (fun _ => true)
  flip : ∀ f, P f → P (fun x => !(f x))
  meet : ∀ f g, P f → P g → P (fun x => f x && g x)
  sep : ∀ a b, a ≠ b → ∃ f, P f ∧ f a ≠ f b

/-- Finite Boolean closure and pairwise separation imply the availability
of every binary statistic. This is a statement of definability only. -/
theorem boolean_complete {A : Type} [Fintype A] {P : (A → Bool) → Prop}
    (h : Replies P) (test : A → Bool) : P test := by
  classical
  have oriented (x y : A) (hne : x ≠ y) : ∃ f, P f ∧ f x = true ∧ f y = false := by
    obtain ⟨f,hf,e⟩ := h.sep x y hne
    cases ex : f x <;> cases ey : f y
    · simp [ex,ey] at e
    · exact ⟨_,h.flip f hf,by simp [ex],by simp [ey]⟩
    · exact ⟨f,hf,ex,ey⟩
    · simp [ex,ey] at e
  have isolate (x : A) (S : Finset A) :
      ∃ f, P f ∧ f x = true ∧ ∀ y ∈ S, x ≠ y → f y = false := by
    induction S using Finset.induction_on with
    | empty => exact ⟨_,h.top,rfl,by simp⟩
    | @insert y S _ ih =>
      obtain ⟨f,hf,fx,fs⟩ := ih
      by_cases he : x = y
      · refine ⟨f,hf,fx,fun z hz hx => fs _ ?_ hx⟩
        exact (Finset.mem_insert.mp hz).resolve_left (by rintro rfl; contradiction)
      obtain ⟨g,hg,gx,gy⟩ := oriented x y he
      refine ⟨_,h.meet f g hf hg,by simp [fx,gx],fun z hz hx => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | ht
      · simp [gy]
      · simp [fs z ht hx]
  have realize (S : Finset A) : ∃ f, P f ∧ ∀ y, f y = true ↔ y ∈ S := by
    induction S using Finset.induction_on with
    | empty => exact ⟨_,h.flip _ h.top,by simp⟩
    | @insert x S _ ih =>
      obtain ⟨f,hf,fs⟩ := ih
      obtain ⟨g,hg,gx,gs⟩ := isolate x Finset.univ
      refine ⟨_,h.flip _ (h.meet _ _ (h.flip _ hf) (h.flip _ hg)),fun y => ?_⟩
      by_cases he : x = y
      · subst y; simp [gx]
      · simp [gs y (Finset.mem_univ _) he,fs y,Ne.symm he]
  obtain ⟨f,hf,he⟩ := realize (Finset.univ.filter (fun y => test y = true))
  have eq : f = test := by
    funext y
    have hy := he y
    cases a : f y <;> cases b : test y <;> simp [a,b] at hy ⊢
  exact eq ▸ hf

def recordable {A : Type} (P : (A → Bool) → Prop) (k : ℕ) :=
  ∃ f : Fin k → A → Bool, (∀ i, P (f i)) ∧ Function.Injective (fun x i => f i x)

/-- Only stored output bits are charged. Gate count, latency and work space
are distinct resources and are not bounded by this theorem. -/
theorem recordable_iff {A : Type} [Fintype A] {P : (A → Bool) → Prop}
    (h : Replies P) (k : ℕ) : recordable P k ↔ bits (Fintype.card A) ≤ k := by
  rw [← code_iff]
  constructor
  · rintro ⟨f,_,hi⟩
    exact ⟨⟨fun x i => f i x,hi⟩⟩
  · rintro ⟨e⟩
    exact ⟨fun i x => e x i,fun _ => boolean_complete h _,e.injective⟩

/-- On blocks, lifted single-position replies suffice if arbitrary Boolean
combinations of outputs across positions are allowed. -/
theorem joint_recordable {A : Type} [Fintype A] {P : (A → Bool) → Prop}
    (h : Replies P) (r k : ℕ) (Q : ((Fin r → A) → Bool) → Prop)
    (top : Q (fun _ => true)) (flip : ∀ f, Q f → Q (fun x => !(f x)))
    (meet : ∀ f g, Q f → Q g → Q (fun x => f x && g x))
    (lift : ∀ i : Fin r, ∀ f, P f → Q (fun x => f (x i))) :
    recordable Q k ↔ bits ((Fintype.card A)^r) ≤ k := by
  have sep (x y : Fin r → A) (hxy : x ≠ y) : ∃ f, Q f ∧ f x ≠ f y := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
    obtain ⟨f,hf,he⟩ := h.sep _ _ hi
    exact ⟨_,lift i f hf,he⟩
  have hq : Replies Q := ⟨top,flip,meet,sep⟩
  rw [recordable_iff hq,Fintype.card_fun,Fintype.card_fin]

end Xinghan.Operational

namespace Xinghan.Operational

/-- Without closure, the only allowed answer is whether the visible
class is one specified value. Every pair is still distinguishable. -/
def singletonTest {n : ℕ} (f : Fin n → Bool) :=
  ∃ a, f = fun x => decide (x = a)

theorem singleton_lower (n k : ℕ)
    (h : recordable (@singletonTest n) k) : n ≤ k + 1 := by
  classical
  obtain ⟨f,hf,hi⟩ := h
  unfold singletonTest at hf
  choose a ha using hf
  let S := Finset.univ.image a
  have bound : S.card ≤ k := Finset.card_image_le.trans (by simp)
  by_contra! hbad
  have hh : 1 < (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hh
  refine hne (hi ?_)
  funext i
  have ex : x ≠ a i := fun e => (Finset.mem_sdiff.mp hx).2
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,e.symm⟩)
  have ey : y ≠ a i := fun e => (Finset.mem_sdiff.mp hy).2
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,e.symm⟩)
  change f i x = f i y
  simp [ha i,ex,ey]

theorem same_visible_classes :
    (∀ x y : Fin 4, x ≠ y → ∃ f, singletonTest f ∧ f x ≠ f y) ∧
    binaryCode (Fin 4) 2 ∧ ¬ recordable (@singletonTest 4) 2 := by
  refine ⟨?_,?_,fun h => (by decide : ¬ 4 ≤ 2 + 1) (singleton_lower _ _ h)⟩
  · intro x y h
    exact ⟨_,⟨x,rfl⟩,by simp [Ne.symm h]⟩
  · rw [code_iff,Fintype.card_fin]
    decide

end Xinghan.Operational
