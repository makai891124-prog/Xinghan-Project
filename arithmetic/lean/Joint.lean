import Proxy
import PrimeStep

namespace Xinghan
open PrimeStep

/-- A central pair is exactly one sufficiently long downward prime edge. -/
theorem centralFall (m j : ℕ) (hm : 2 < m) (hj : 3 ≤ j) :
    (∃ p ∈ windows (2*m) j, (2*m-p).Prime) ↔
      ∃ k, Fall m k ∧ 2*m ≤ j*(m-k) := by
  have inside (p : ℕ) (hp : p ≤ 2*m) :
      j*p ≤ (j-1)*(2*m) ↔ 2*m ≤ j*(2*m-p) := by
    have he := Nat.mul_le_mul_left j hp
    rw [Nat.sub_mul,one_mul,Nat.mul_sub]
    have hh := Nat.mul_le_mul_right (2*m) (show 1 ≤ j by omega)
    rw [one_mul] at hh
    omega
  constructor
  · rintro ⟨p,hp,hq⟩
    obtain ⟨hr,hpr,hl,hu⟩ := Finset.mem_filter.mp hp
    have hpm := Finset.mem_range.mp hr
    have hv := (inside p hpm.le).mp hu
    have op := hpr.eq_two_or_odd.resolve_left (by
      rintro rfl
      have := hq.eq_two_or_odd
      omega)
    have oq : (2*m-p)%2 = 1 := by omega
    by_cases h : 2*m-p ≤ p
    · refine ⟨p-m,?_,by rwa [show m-(p-m)=2*m-p by omega]⟩
      convert Fall.pair p (2*m-p) hpr hq h op oq using 1 <;> omega
    · refine ⟨m-p,?_,by rwa [show m-(m-p)=p by omega]⟩
      convert Fall.pair (2*m-p) p hq hpr (by omega) oq op using 1 <;> omega
  · rintro ⟨k,hk,hl⟩
    obtain ⟨hp,hq,ha⟩ := hk.form hm
    have he : 2*m-(m+k) = m-k := by omega
    refine ⟨m+k,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),hp,hl.trans (Nat.mul_le_mul_left j (by omega)),
        (inside _ (by omega)).mpr ?_⟩,by rwa [he]⟩
    rwa [he]

def shortFalls (m j : ℕ) := ∀ k, Fall m k → j*(m-k) < 2*m

theorem noPair_short (m j : ℕ) (hm : 2 < m) (hj : 3 ≤ j) :
    (∀ p ∈ windows (2*m) j, ¬ (2*m-p).Prime) ↔ shortFalls m j := by
  have h := not_congr (centralFall m j hm hj)
  push Not at h
  exact h

theorem windowGraph (m j : ℕ) (hm : 2 < m) (hj : 3 ≤ j)
    (hN : j^3 < 2*m) (h4 : 4 ∣ 2*m) :
    certificate (2*m) j ↔ shortFalls m j ∧ ratioSafe (2*m) j := by
  rw [exactDual _ _ hj hN h4, noPair_short _ _ hm hj,ratio_iff _ _ (by omega)]

def graphTarget : Prop :=
  ∀ j : ℕ, 3 ≤ j → ∀ K : ℕ, ∃ m : ℕ, 2 < m ∧ K ≤ 2*m ∧ j^3 < 2*m ∧
      4 ∣ 2*m ∧ Real.exp 10 < ((2*m:ℕ):ℝ) ∧ LocalGRH (2*m) ∧
      shortFalls m j ∧ ratioSafe (2*m) j

theorem jointReduction : Prepared ↔ graphTarget := by
  rw [exactWindowReduction]
  constructor
  · intro h j hj K
    obtain ⟨N,_,hk,hjN,h4,hs,hg,hp,hr⟩ := h j hj K
    have hb := Nat.pow_le_pow_left hj 3
    have he : 2 ∣ N := dvd_trans (by decide : 2 ∣ 4) h4
    obtain ⟨m,rfl⟩ := he
    exact ⟨m,by omega,hk,hjN,h4,hs,hg,(noPair_short _ _ (by omega) hj).mp hp,hr⟩
  · intro h j hj K
    obtain ⟨m,hm,hk,hjN,h4,hs,hg,hp,hr⟩ := h j hj K
    exact ⟨2*m,⟨by omega⟩,hk,hjN,h4,hs,hg,(noPair_short _ _ hm hj).mpr hp,hr⟩

/-- Under the binary conjecture a hypothetical sieve obstruction can
still have descending edges, but every step must be relatively short. -/
theorem forcedShort (h : Prepared) (bg : BinaryGoldbach) (j K : ℕ) (hj : 3 ≤ j) :
    ∃ m, K ≤ 2*m ∧ (∃ k, Fall m k) ∧ shortFalls m j ∧ ratioSafe (2*m) j := by
  obtain ⟨m,hm,hk,_,_,_,_,hu,hr⟩ := jointReduction.mp h j hj K
  exact ⟨m,hk,(split_iff hm).mp (bg m hm.le),hu,hr⟩

end Xinghan
