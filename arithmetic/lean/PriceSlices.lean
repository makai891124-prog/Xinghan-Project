import Mathlib

namespace Xinghan.PriceSlices
open Polynomial Finset
set_option maxHeartbeats 1000000

theorem read_roots {d : ℕ} (hd : 0 < d) (p : ℝ[X])
    (hdeg : p.natDegree ≤ d) (a : Fin d → ℝ)
    (ha : Function.Injective a)
    (h : ∀ i, eval (a i) p = 0) :
    p.coeff d = p.leadingCoeff ∧
    p.coeff (d-1) = -p.leadingCoeff * ∑ i, a i := by
  let u : ℝ[X] := ∏ i, (X - C (a i))
  have dv : u ∣ p := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_) fun i _ => ?_
    · exact pairwise_coprime_X_sub_C ha hij
    · exact dvd_iff_isRoot.mpr (h i)
  have du : u.natDegree = d := by simp [u]
  have mu : u.Monic := monic_prod_X_sub_C a univ
  have e := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le mu dv (hdeg.trans du.ge)
  have t : u.coeff d = 1 := by
    rw [← du]
    exact mu
  have s : u.coeff (d-1) = -∑ i, a i := by
    conv_lhs => rw [← du, ← nextCoeff_of_natDegree_pos (hd.trans_le du.ge)]
    exact prod_X_sub_C_nextCoeff a
  constructor
  · conv_lhs => rw [e,coeff_C_mul,t,mul_one]
  · conv_lhs => rw [e,coeff_C_mul,s]
    ring

theorem impossible {d : ℕ} (hd : 0 < d) (p q : ℝ[X])
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (hp0 : eval 0 p = 1) (hdiff : (q-p).natDegree < d-1)
    (a b : Fin d → ℝ) (ha : Function.Injective a) (hb : Function.Injective b)
    (hz : ∀ i, eval (a i) p = 0) (hw : ∀ i, eval (b i) q = 0)
    (hle : ∀ i, b i ≤ a i) (hlt : ∃ i, b i < a i) : False := by
  obtain ⟨he,hf⟩ := read_roots hd p hp a ha hz
  obtain ⟨hg,hh⟩ := read_roots hd q hq b hb hw
  have eq := coeff_eq_zero_of_natDegree_lt (show (q-p).natDegree < d by omega)
  rw [coeff_sub,he,hg,sub_eq_zero] at eq
  have e := coeff_eq_zero_of_natDegree_lt hdiff
  rw [coeff_sub,hf,hh,eq,sub_eq_zero] at e
  have hp' : p ≠ 0 := by
    intro h
    simp [h] at hp0
  have ne := neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp')
  exact (sum_lt_sum (fun i _ => hle i) (by
    obtain ⟨i,h⟩ := hlt
    exact ⟨i,mem_univ i,h⟩)).ne (mul_left_cancel₀ ne e)

def lo (n i : ℕ) : ℕ := if i < 2*n then i+1 else 2*i-2*n+2
def hi (n i : ℕ) : ℕ := if i < 2*n then i+1 else 2*i-2*n+3
def lo' (n j i : ℕ) : ℕ := if i+1 < 2*n then i else if i ≤ j then 2*i+1-2*n else 2*i-2*n
def hi' (n j i : ℕ) : ℕ := if i+1 < 2*n then i else if i < j then 2*i+2-2*n else 2*i+1-2*n

theorem rigid (n : ℕ) (hn : 1 ≤ n) (p q : ℝ[X])
    (hp : p.natDegree ≤ 3*n) (hq : q.natDegree ≤ 3*n)
    (hp0 : eval 0 p = 1) (hdiff : (q-p).natDegree < 3*n-1)
    (hl : ∀ k : ℕ, 1 ≤ k → k ≤ 2*n → eval (k:ℝ) p = 0)
    (hl' : ∀ k : ℕ, k+2 ≤ 2*n → eval (k:ℝ) q = 0)
    (hpair : ∀ k : ℕ, 2*n+2 ≤ k → k ≤ 4*n →
      eval (k:ℝ) p = 0 ∨ eval ((k+1 : ℕ):ℝ) p = 0)
    (hpair' : ∀ k : ℕ, 2*n ≤ k+1 → k < 4*n-1 →
      eval (k:ℝ) q = 0 ∨ eval ((k+1 : ℕ):ℝ) q = 0)
    (hv : ∀ k : ℕ, 2*n < k → k ≤ 4*n-1 →
      eval (k:ℝ) p = 0 ∨ eval (k:ℝ) q = 0) : False := by
  have key : ∃ j : ℕ, 2*n ≤ j ∧ j < 3*n ∧ eval ((2*j+1-2*n:ℕ):ℝ) q = 0 := by
    by_contra! he
    obtain ⟨w,hw,hw'⟩ : ∃ w : ℕ, 4*n ≤ w ∧ eval (w:ℝ) p = 0 := by
      rcases hpair (4*n) (by omega) le_rfl with h|h
      · exact ⟨_, le_rfl, h⟩
      · exact ⟨4*n+1, by omega,h⟩
    let r : Fin (3*n+1) → ℕ := fun i =>
      if i.val < 2*n then i.val+1 else if i.val < 3*n then 2*i.val+1-2*n else w
    have u : StrictMono r := by
      intro i j hij
      have hlt : i.val < j.val := hij
      unfold r
      split_ifs <;> omega
    have rt : ∀ i, eval (r i:ℝ) p = 0 := by
      intro i
      unfold r
      split
      · exact hl _ (by omega) (by omega)
      · split
        · exact (hv _ (by omega) (by omega)).resolve_right (he i (by omega) (by omega))
        · exact hw'
    let f : Fin (3*n+1) → ℝ := fun i => ↑(r i)
    have dv : (∏ i, (X - C (f i))) ∣ p := by
      refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_) fun i _ => ?_
      · have inj : Function.Injective f := fun _ _ e => u.injective (Nat.cast_injective e)
        exact pairwise_coprime_X_sub_C inj hij
      · exact dvd_iff_isRoot.mpr (rt i)
    have np : p ≠ 0 := by intro h; simp [h] at hp0
    have g := natDegree_le_of_dvd dv np
    simp at g
    omega
  obtain ⟨j,hj,hj',hjz⟩ := key
  have h : ∀ i : Fin (3*n), ∃ a : ℕ, lo n i ≤ a ∧ a ≤ hi n i ∧ eval (a:ℝ) p = 0 := by
    intro i
    unfold lo hi
    split
    · exact ⟨i.val+1,le_rfl,le_rfl,hl _ (by omega) (by omega)⟩
    · rcases hpair (2*i.val-2*n+2) (by omega) (by omega) with v|v
      · exact ⟨_,le_rfl,by omega,v⟩
      · exact ⟨_,by omega,le_rfl,v⟩
  have h' : ∀ i : Fin (3*n), ∃ b : ℕ, lo' n j i ≤ b ∧ b ≤ hi' n j i ∧ eval (b:ℝ) q = 0 := by
    intro i
    unfold lo' hi'
    split
    · exact ⟨i.val,le_rfl,le_rfl,hl' _ (by omega)⟩
    · by_cases ht : i.val < j
      · rw [ite_eq_left ht.le,ite_eq_left ht]
        rcases hpair' (2*i.val+1-2*n) (by omega) (by omega) with v|v
        · exact ⟨_,le_rfl,by omega,v⟩
        · exact ⟨2*i.val+1-2*n+1,by omega,by omega,v⟩
      · rw [ite_eq_right ht]
        by_cases hx : i.val = j
        · rw [ite_eq_left hx.le,hx]
          exact ⟨_,le_rfl,le_rfl,hjz⟩
        · rw [ite_eq_right (by omega : ¬ i.val ≤ j)]
          rcases hpair' (2*i.val-2*n) (by omega) (by omega) with v|v
          · exact ⟨_,le_rfl,by omega,v⟩
          · exact ⟨2*i.val-2*n+1,by omega,by omega,v⟩
  choose a al au az using h
  choose b bl bu bz using h'
  have ma : StrictMono a := by
    intro i l hij
    have hlt : i.val < l.val := hij
    exact lt_of_le_of_lt (au i) (lt_of_lt_of_le (by unfold hi lo;split_ifs <;> omega) (al l))
  have mb : StrictMono b := by
    intro i l hij
    have hlt : i.val < l.val := hij
    exact lt_of_le_of_lt (bu i) (lt_of_lt_of_le (by unfold hi' lo';split_ifs <;> omega) (bl l))
  refine impossible (by omega) p q hp hq hp0 hdiff (fun i => ↑(a i)) (fun i => ↑(b i))
    (fun i j e => ma.injective (Nat.cast_injective e))
    (fun i j e => mb.injective (Nat.cast_injective e)) az bz ?_ ?_
  · intro i
    exact_mod_cast (bu i).trans (le_trans (by unfold hi' lo;split_ifs <;> omega) (al i))
  · let i : Fin (3*n) := ⟨0,by omega⟩
    refine ⟨i,?_⟩
    exact_mod_cast lt_of_le_of_lt (bu i) (lt_of_lt_of_le (by have h0 : i.val = 0 := rfl;unfold hi' lo;split_ifs <;> omega) (al i))

end Xinghan.PriceSlices