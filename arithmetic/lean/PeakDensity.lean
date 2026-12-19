import PeakArea

namespace Xinghan.Absorb
open PrimeStep PeakDescent Orbit CutRange Finset Filter
open scoped Classical

/-- Cumulative low row count, with arbitrary fixed positive constant. -/
noncomputable def shortage (c : ℝ) (x : ℕ) :=
  (pairs (2*x):ℝ) * Real.log (2*(x:ℝ)) ^ 2 < c*(2*(x:ℝ))

def LowInput (c θ : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 1 ≤ B →
    (((range (B+1)).filter (shortage c)).card:ℝ) ≤ C*(B:ℝ)^θ

theorem scarce (p : ∀ k, Plenty k) {c : ℝ} (hc : 0<c) :
    ∀ᶠ x : ℕ in atTop, ¬Ground x → shortage c x := by
  obtain ⟨K,hK⟩ := dyadic p
  obtain ⟨N,hN⟩ := exists_nat_gt (8*(K:ℝ)/c)
  filter_upwards [eventually_ge_atTop (2^N),eventually_ge_atTop 3] with m hm h3 h
  let n := Nat.log 2 m + 1
  have hm0 : 0 < m := by omega
  have L : m < 2^n := Nat.lt_pow_succ_log_self (by decide) _
  have H : 2^n ≤ 2*m := by
    dsimp [n]
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hm0.ne')
  have hn : N < n := Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hm)
  have hj : (failed m).card * n^3 ≤ K*(2*m) := by
    have s : failed m ⊆ failed (2^n) := filter_subset_filter _ (range_mono L.le)
    exact le_trans (Nat.mul_le_mul_right _ (card_le_card s)) ((hK n).trans (Nat.mul_le_mul_left K H))
  have hp : (2:ℝ)*(m:ℝ) ≤ (2:ℝ)^(2*n) := by
    have : 2*m ≤ 2^(2*n) := by
      refine (Nat.mul_le_mul_left 2 L.le).trans ?_
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  have hpos : 1 < (2:ℝ)*m := by exact_mod_cast (show 1<2*m by omega)
  have hu : Real.log (2*(m:ℝ)) ≤ 2*(n:ℝ) := by
    have v := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at v
    push_cast at v
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have sub : children m ⊆ failed m := by
    intro y hy
    have z := cm.mp hy
    exact mem_filter.mpr ⟨mem_range.mpr z.lt,fun d => down h z d.ground⟩
  have hq : (pairs (2*m):ℝ) ≤ 2*((failed m).card:ℝ) := by
    exact_mod_cast (pc (show 2 < m by omega)).trans (Nat.mul_le_mul_left 2 (card_le_card sub))
  have hr : ((failed m).card:ℝ)*(n:ℝ)^3 ≤ (K:ℝ)*(2*(m:ℝ)) := by exact_mod_cast hj
  have hz : 8*(K:ℝ)<(n:ℝ)*c := (div_lt_iff₀ hc).mp (hN.trans (by exact_mod_cast hn))
  unfold shortage
  refine lt_of_le_of_lt (mul_le_mul hq (pow_le_pow_left₀ (Real.log_pos hpos).le hu 2)
    (by positivity) (by positivity)) ?_
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ n)
  linarith only [hr,mul_lt_mul_of_pos_right hz (by positivity : (0:ℝ) < m)]

theorem thin {c θ : ℝ} (p : ∀ k, Plenty k) (a : LowInput c θ) (hc : 0<c) (ht : 0≤θ) :
    ∃ K, Thin θ K := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (scarce p hc)
  obtain ⟨C,hC,hg⟩ := a
  refine ⟨(N:ℝ)+C,fun B hb => ?_⟩
  have s : dark B ⊆ range N ∪ (range (B+1)).filter (shortage c) := by
    intro x hx
    obtain ⟨b,g⟩ := dm.mp hx
    by_cases u : x<N
    · exact mem_union_left _ (mem_range.mpr u)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hN x (by omega) g⟩)
  have k := (card_le_card s).trans (card_union_le _ _)
  rw [card_range] at k
  rw [add_mul]
  refine le_trans (by exact_mod_cast k : ((dark B).card:ℝ) ≤
    N + (((range (B+1)).filter (shortage c)).card:ℝ)) ?_
  exact add_le_add (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (by exact_mod_cast hb) ht)) (hg B hb)

theorem success {θ β c C : ℝ} (p : ∀ k, Plenty k) (a : LowInput c θ)
    (hc : 0<c) (ht : 0≤θ) (s : Supply β C) (hb : 0≤β) (hC : 0<C)
    (h : θ+β < 1) : ∀ x, PrimeReach x := by
  obtain ⟨K,t⟩ := thin p a hc ht
  exact reached s t hb hC h

end Xinghan.Absorb

#print axioms Xinghan.Absorb.success
#print axioms Xinghan.Absorb.count
#print axioms Xinghan.Absorb.bridge
#print axioms Xinghan.Absorb.area
#print axioms Xinghan.Absorb.confluence

