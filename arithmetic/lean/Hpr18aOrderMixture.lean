import Mathlib

theorem Conjectures.Goldbach.Hpr18aOrderMixture : (by
  classical
  exact
    ∀ (I : Finset ℕ) (c : ℕ → ℕ) (e : ℕ → ℚ) (B : ℚ),
      (∃ i ∈ I, c i = 0) → (∀ i ∈ I, 0 ≤ e i) → 0 ≤ B →
      ∃ i ∈ I, ∃ j ∈ I, ∃ t p : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ p ∧
        (t*c i + (1-t)*c j ≤ B) ∧ p*(B - (t*c i + (1-t)*c j)) = 0 ∧
        e i + p*c i = e j + p*c j ∧ (∀ k ∈ I, e i + p*c i ≤ e k + p*c k) ∧
        ∀ w : ℕ → ℚ, (∀ k ∈ I, 0 ≤ w k) → (∑ k ∈ I, w k) = 1 →
          (∑ k ∈ I, w k * c k) ≤ B → t*e i + (1-t)*e j ≤ ∑ k ∈ I, w k * e k) := by
  classical
  intro I c e B hzero _ hB
  suffices core : ∃ i ∈ I, ∃ j ∈ I, ∃ t p : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ p ∧
        (t*c i + (1-t)*c j ≤ B) ∧ p*(B - (t*c i + (1-t)*c j)) = 0 ∧
        e i + p*c i = e j + p*c j ∧ (∀ k ∈ I, e i + p*c i ≤ e k + p*c k) by
    obtain ⟨i,hi,j,hj,t,p,ht,ht',hp,hb,hs,he,hm⟩ := core
    refine ⟨i,hi,j,hj,t,p,ht,ht',hp,hb,hs,he,hm,?_⟩
    intro w hw hu hc
    have havg : t*e i + (1-t)*e j + p*B = e i + p*c i := by
      linear_combination (t-1)*he + hs
    have hlower : e i + p*c i ≤ (∑ k ∈ I, w k * e k) + p * ∑ k ∈ I, w k * c k := by
      calc
        _ = ∑ k ∈ I, w k * (e i + p*c i) := by rw [← Finset.sum_mul,hu,one_mul]
        _ ≤ ∑ k ∈ I, w k * (e k + p*c k) :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hm k hk) (hw k hk)
        _ = _ := by
          rw [Finset.mul_sum,← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
    linarith only [havg,hlower,mul_le_mul_of_nonneg_left hc hp]
  obtain ⟨u,hu,hcu⟩ := hzero
  obtain ⟨g,hg,hgmin⟩ := Finset.exists_min_image I e ⟨u,hu⟩
  by_cases hgcost : (c g : ℚ) ≤ B
  · refine ⟨g,hg,g,hg,1,0,by norm_num,le_rfl,le_rfl,?_,by ring,rfl,?_⟩
    · simpa using hgcost
    · simpa using hgmin
  let L := I.filter (fun k => (c k : ℚ) ≤ B)
  let H := I.filter (fun k => B < (c k : ℚ))
  have hL : L.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨hu,by simpa [hcu] using hB⟩⟩
  have hgH : g ∈ H := Finset.mem_filter.mpr ⟨hg,lt_of_not_ge hgcost⟩
  have pos (a : ℕ) (ha : a ∈ L) (b : ℕ) (hb : b ∈ H) : 0 < (c b : ℚ) - c a :=
    sub_pos.mpr (lt_of_le_of_lt (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
  let slope := fun a b => (e a - e b) / ((c b : ℚ) - c a)
  have hmax (a : ℕ) := Finset.exists_max_image H (slope a) ⟨g,hgH⟩
  choose pick hmem hbest using hmax
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image L (fun a => slope a (pick a)) hL
  let j := pick i
  have hj : j ∈ H := hmem i
  let p := slope i j
  have hgap := pos i hi j hj
  have hiI := (Finset.mem_filter.mp hi).1
  have hjI := (Finset.mem_filter.mp hj).1
  have hp : 0 ≤ p :=
    (div_nonneg (sub_nonneg.mpr (hgmin i hiI)) (pos i hi g hgH).le).trans (hbest i g hgH)
  have he : e i + p*c i = e j + p*c j := by
    have h : p * ((c j:ℚ) - c i) = e i - e j := div_mul_cancel₀ _ hgap.ne'
    linarith only [h]
  have hH (b : ℕ) (hb : b ∈ H) : e i + p*c i ≤ e b + p*c b := by
    have h : slope i b ≤ p := hbest i b hb
    have hs := (div_le_iff₀ (pos i hi b hb)).mp h
    linarith only [hs]
  let t := ((c j:ℚ) - B) / ((c j:ℚ) - c i)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj).2.le) hgap.le
  have ht' : t ≤ 1 := (div_le_one hgap).mpr (sub_le_sub_left (Finset.mem_filter.mp hi).2 _)
  have havg : t*c i + (1-t)*c j = B := by
    have h : t * ((c j:ℚ) - c i) = (c j:ℚ) - B := div_mul_cancel₀ _ hgap.ne'
    linarith only [h]
  refine ⟨i,hiI,j,hjI,t,p,ht,ht',hp,havg.le,by rw [havg,sub_self,mul_zero],he,?_⟩
  intro k hk
  rcases le_or_gt (c k:ℚ) B with hlo | hhi
  · have hkL : k ∈ L := Finset.mem_filter.mpr ⟨hk,hlo⟩
    have hk' : p ≤ slope k (pick k) := hmin k hkL
    have hs := (le_div_iff₀ (pos k hkL _ (hmem k))).mp hk'
    linarith only [hs,hH _ (hmem k)]
  · exact hH k (Finset.mem_filter.mpr ⟨hk,hhi⟩)
