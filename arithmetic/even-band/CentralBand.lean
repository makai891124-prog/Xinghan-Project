import Mathlib

/-
Chan-Liang Chung, arXiv:2612.11603, Conjecture 5.3.
The statement on the left of exact_reduction is the platform statement, adapted
from The Formal Conjectures Authors, Apache-2.0, FormalConjectures/Arxiv/
2612.11603/CentralBinomialGcd.lean at 3bc39c3ca064f803f3c959ece04039846e6b3b33.
This file proves a reduction and subfamilies. The residual case is open.
-/
-- Chung's coprime central band, n = 2^r + 2.
-- Index k = u+2, with u odd. Two adjacent-row identities give the exact valuation.
namespace CentralBand

private theorem vstep (a b : ℕ) (h : b ≤ a) :
    ((a+1).choose (b+1)).factorization 2 + (b+1).factorization 2 =
    (a+1).factorization 2 + (a.choose b).factorization 2 := by
  have eq := congrArg (fun t : ℕ => t.factorization 2) (Nat.add_one_mul_choose_eq a b)
  have h1 := (Nat.choose_pos h).ne'
  have h2 := (Nat.choose_pos (Nat.succ_le_succ h)).ne'
  simpa only [Nat.factorization_mul (Nat.succ_ne_zero _) h1,
    Nat.factorization_mul h2 (Nat.succ_ne_zero _), Finsupp.add_apply] using eq.symm

theorem exact_two (r u : ℕ) (hr : 2 ≤ r) (hu : Odd u) (hle : u ≤ 2^r) :
    ((2^r+2).choose (u+2)).factorization 2 + (u+1).factorization 2 = r+1 := by
  obtain ⟨s,rfl⟩ : ∃ s, r = s+2 := ⟨r-2, by omega⟩
  obtain ⟨j,rfl⟩ := hu
  have hzero : 2^(s+2) = 4*2^s := by ring
  have vn : (2^(s+2) + 2).factorization 2 = 1 := by
    rw [show 2^(s+2) + 2 = 2*(2*2^s+1) by omega,
        Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*2^s+1)]
    simp [Nat.prime_two.factorization_self]
  have h₀ := Nat.factorization_choose_prime_pow_add_factorization Nat.prime_two hle (by omega)
  have h₁ := vstep (2^(s+2)) (2*j+1) hle
  have h₂ := vstep (2^(s+2)+1) (2*j+1+1) (Nat.succ_le_succ hle)
  rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*j+1)] at h₀
  rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2^(s+2)+1)] at h₁
  rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*j+1+1+1), vn] at h₂
  change ((2^(s+2)+1+1).choose (2*j+1+1+1)).factorization 2 + (2*j+1+1).factorization 2 = s+2+1
  omega


theorem lower_two (s k : ℕ) (hk : 2 < k) (hl : k < 2^(s+2))
    (hc : Nat.Coprime (2^(s+2)+2) k) :
    8 ∣ (2^(s+2)+2).choose k := by
  have hpow : 2^(s+2) = 4*2^s := by ring
  have hodd : ¬2 ∣ k := by
    intro h
    have hh := Nat.Coprime.of_dvd (by omega : 2 ∣ 2^(s+2)+2) h hc
    exact absurd (hh.eq_one_of_dvd (dvd_refl 2)) (by decide)
  have hne : k ≠ 2*2^s+1 := by
    intro h
    have hd : k ∣ 2^(s+2)+2 := ⟨2, by omega⟩
    have := hc.symm.eq_one_of_dvd hd
    omega
  have hund : ¬ 2^(s+1) ∣ k-1 := by
    rintro ⟨m,hm⟩
    rw [pow_succ] at hm
    by_cases hsmall : m ≤ 1
    · rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl <;> simp at hm <;> omega
    · have h := Nat.mul_le_mul_left (2^s*2) (show 2 ≤ m by omega)
      omega
  have hval := mt (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : k-1 ≠ 0)).mpr hund
  obtain ⟨u,rfl⟩ : ∃ u, k = u+2 := ⟨k-2, by omega⟩
  have eq := exact_two (s+2) u (by omega) (by rw [Nat.odd_iff]; omega) (by omega)
  rw [show u+2-1=u+1 by omega] at hval
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (k := 3)
    (Nat.choose_pos (by omega : u+2 ≤ 2^(s+2)+2)).ne').mpr (by omega)


theorem attaining_two (s : ℕ) (hs : 1 ≤ s) :
    let k := 2^s+1
    2 < k ∧ k < 2^(s+2) ∧ Nat.Coprime (2^(s+2)+2) k ∧
    ¬16 ∣ (2^(s+2)+2).choose k := by
  dsimp only
  obtain ⟨b,rfl⟩ : ∃ b, s = b+1 := ⟨s-1, by omega⟩
  have hpow : 2^(b+1+2) = 4*2^(b+1) := by ring
  have hsmall : 2^(b+1) = 2*2^b := by ring
  have hpos : 0 < 2^b := pow_pos (by decide) _
  refine ⟨by omega, by omega, ?_, ?_⟩
  · let d := Nat.gcd (2^(b+1+2)+2) (2^(b+1)+1)
    have hx : d ∣ 2^(b+1+2)+2 := Nat.gcd_dvd_left _ _
    have hy : d ∣ 2^(b+1)+1 := Nat.gcd_dvd_right _ _
    have hz := Nat.dvd_sub (dvd_mul_of_dvd_left hy 4) hx
    rw [show (2^(b+1)+1)*4-(2^(b+1+2)+2)=2 by omega] at hz
    have := Nat.le_of_dvd (by decide) hz
    change d = 1
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with h|h|h <;> rw [h] at hy <;> omega
  · let u := 2^(b+1)-1
    have he : u+1 = 2^(b+1) := by unfold u; omega
    have eq := exact_two (b+1+2) u (by omega) (by rw [Nat.odd_iff]; omega) (by omega)
    rw [show u+2 = 2^(b+1)+1 by omega, he, Nat.factorization_pow_self Nat.prime_two] at eq
    exact mt (Nat.prime_two.pow_dvd_iff_le_factorization (k := 4)
      (Nat.choose_pos (by omega : 2^(b+1)+1 ≤ 2^(b+1+2)+2)).ne').mp (by omega)


theorem threshold (r : ℕ) (hr : 0 < r) (h6 : r % 6 = 0) :
    sSup {m : ℕ | m ≤ 2^r+2 ∧ IsPrimePow m} = 2^r := by
  obtain ⟨a, ha⟩ : ∃ a, r = 6*a := ⟨r/6, by omega⟩
  let x := 4^a
  have hx : 1 < x := one_lt_pow₀ (by decide) (by omega)
  have hm : x % 3 = 1 := by
    unfold x
    rw [Nat.pow_mod, show 4 % 3 = 1 by decide, one_pow]
    decide
  have he : 2^r = x^3 := by
    rw [ha, show 6*a = 2*a*3 by ring, pow_mul, pow_mul]
    rfl
  have h3 : 3 ∣ 2^r+2 := by
    rw [he, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hm]
  apply IsGreatest.csSup_eq
  refine ⟨⟨by omega, Nat.prime_two.isPrimePow.pow hr.ne'⟩, ?_⟩
  rintro m ⟨hmax,hpp⟩
  by_contra! hlt
  have uniq := isPrimePow_iff_unique_prime_dvd.mp hpp
  rcases (show m = 2^r+2 ∨ m = 2^r+1 by omega) with rfl|rfl
  · have h2 : 2 ∣ 2^r+2 := dvd_add (dvd_pow_self _ hr.ne') (dvd_refl _)
    exact absurd (uniq.unique (y₁ := 2) (y₂ := 3) ⟨Nat.prime_two,h2⟩ ⟨Nat.prime_three,h3⟩) (by decide)
  · let y := x^2-x+1
    have hy : 1 < y := by
      have : x < x^2 := by nlinarith
      unfold y; omega
    have e1 : 2^r+1 = (x+1)*y := by
      rw [he]; unfold y
      have hxx : x ≤ x^2 := by nlinarith
      zify [hxx]
      ring
    obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd (by omega : x+1 ≠ 1)
    obtain ⟨q,hq,hqy⟩ := Nat.exists_prime_and_dvd hy.ne'
    rw [e1] at uniq
    have eq : p = q := uniq.unique ⟨hp,dvd_mul_of_dvd_left hpx _⟩ ⟨hq,dvd_mul_of_dvd_right hqy _⟩
    subst q
    have e2 : y - (x+1)*(x-2) = 3 := by
      unfold y
      have hxx : x ≤ x^2 := by nlinarith
      have hxt : 2 ≤ x := hx
      have hsub : (x+1)*(x-2) ≤ x^2-x+1 := by
        zify [hxx,hxt]; nlinarith
      zify [hsub,hxx,hxt]; ring
    have hd := Nat.dvd_sub hqy (dvd_mul_of_dvd_left hpx (x-2))
    rw [e2] at hd
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
    subst p; omega


def band (r : ℕ) := (Finset.Ioo 2 (2^r)).filter (Nat.Coprime (2^r+2))
def D (r : ℕ) := (band r).gcd ((2^r+2).choose ·)

theorem band_lower (s : ℕ) : 2^(s+2+2)+8 ∣ D (s+2) := by
  apply Finset.dvd_gcd
  intro k hk
  obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hk
  obtain ⟨hl,hh⟩ := Finset.mem_Ioo.mp hm
  have h8 := lower_two s k hl hh hc
  have hn : 2^(s+2)+2 ∣ (2^(s+2)+2).choose k := by
    apply hc.dvd_of_dvd_mul_right
    cases k with
    | zero => omega
    | succ b =>
      rw [← Nat.add_one_mul_choose_eq]
      exact dvd_mul_right _ _
  have hn' : 2*2^s+1 ∣ (2^(s+2)+2).choose k := by
    exact dvd_trans (show 2*2^s+1 ∣ 2^(s+2)+2 from ⟨2,by ring⟩) hn
  have hcop : Nat.Coprime (2*2^s+1) (2^3) :=
    Nat.Coprime.pow_right 3 (Nat.coprime_two_right.mpr ⟨2^s, rfl⟩)
  rw [show 2^(s+2+2)+8 = (2*2^s+1)*2^3 by ring]
  exact hcop.mul_dvd_of_dvd_of_dvd hn' h8

theorem band_two (s : ℕ) (hs : 1 ≤ s) : ¬16 ∣ D (s+2) := by
  obtain ⟨h1,h2,h3,h4⟩ := attaining_two s hs
  have hm : 2^s+1 ∈ band (s+2) := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h1,h2⟩,h3⟩
  exact fun h => h4 (dvd_trans h (Finset.gcd_dvd hm))

theorem beyond (p n a : ℕ) (hp : p.Prime) :
    n.choose (p^a) ≡ n / p^a [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction a generalizing n with
  | zero => simp [Nat.ModEq]
  | succ a ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p) (n := n) (k := p^(a+1))
    rw [pow_succ, Nat.mul_mod_left, Nat.choose_zero_right, one_mul,
      Nat.mul_div_cancel _ hp.pos] at h
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    rw [mul_comm (p^a) p] at h
    exact h.trans (ih _)

theorem outside (r p : ℕ) (hr : 0 < r) (h6 : r % 6 = 0)
    (hp : p.Prime) (hp2 : 2 < p) (hn : ¬p ∣ 2^r+2) : ¬p ∣ D r := by
  let n := 2^r+2
  by_cases hbig : n < p
  · obtain ⟨s,hs,he⟩ : ∃ s, 1 ≤ s ∧ r=s+2 := ⟨r-2, by omega, by omega⟩
    obtain ⟨h1,h2,h3,_⟩ := attaining_two s hs
    have hm : 2^s+1 ∈ band (s+2) := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h1,h2⟩,h3⟩
    intro hd
    rw [he] at hd
    have hd' : p ∣ (2^(s+2)+2).choose (2^s+1) := dvd_trans hd (Finset.gcd_dvd hm)
    have hfac : p ∣ Nat.factorial (2^(s+2)+2) := by
      rw [← Nat.choose_mul_factorial_mul_factorial (by omega : 2^s+1 ≤ 2^(s+2)+2)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd' _) _
    have := hp.dvd_factorial.mp hfac
    unfold n at hbig; rw [he] at hbig; omega
  have hpn : p ≤ n := by omega
  let a := Nat.log p n
  have ha : 1 ≤ a := Nat.le_log_of_pow_le hp.one_lt (by simpa)
  have hpa := Nat.pow_log_le_self p (show n ≠ 0 by unfold n; omega)
  have h2 : 2 < p^a := lt_of_lt_of_le hp2 (by simpa using Nat.pow_le_pow_right hp.pos ha)
  have hmax : p^a ≤ 2^r := by
    rw [← threshold r hr h6]
    exact le_csSup ⟨n, fun x hx => hx.1⟩ ⟨hpa, hp.isPrimePow.pow (by omega)⟩
  have hneq : p^a ≠ 2^r := by
    intro e
    have hd : p ∣ 2^r := e ▸ (dvd_pow_self p (by omega : a ≠ 0))
    have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow hd)
    omega
  have hmem : p^a ∈ band r := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr
    ⟨h2,by omega⟩,(hp.coprime_iff_not_dvd.mpr hn).symm.pow_right a⟩
  intro hd
  have hdc : p ∣ n.choose (p^a) := dvd_trans hd (Finset.gcd_dvd hmem)
  rw [Nat.dvd_iff_mod_eq_zero, show n.choose (p^a) % p = _ from beyond p n a hp] at hdc
  have lt : n/p^a < p := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]
    exact Nat.lt_pow_succ_log_self hp.one_lt n
  have h1 := Nat.div_pos hpa (by positivity)
  rw [Nat.mod_eq_of_lt lt] at hdc
  exact h1.ne' hdc

theorem five_coprime (r : ℕ) (h6 : r % 6 = 0) : Nat.Coprime (2^r+2) 5 := by
  apply Nat.Coprime.symm
  rw [(by decide : Nat.Prime 5).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
  have hh : (2^4) % 5 = 1 := by decide
  rw [show r = 4*(r/4) + r%4 by omega, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod,
    Nat.pow_mod (2^4), hh, one_pow]
  rcases (show r%4 = 0 ∨ r%4 = 2 by omega) with h|h <;> rw [h] <;> decide

theorem avoid_small (p n j : ℕ) (hp : p.Prime) (hn : p ∣ n)
    (hj : j < p) (hjn : j < n) : ¬p ∣ (n-1).choose j := by
  induction j with
  | zero => simpa using hp.not_dvd_one
  | succ j ih =>
    intro h
    have hd := dvd_mul_of_dvd_left h (j+1)
    rw [Nat.choose_succ_right_eq] at hd
    have hd' := (hp.dvd_mul.mp hd).resolve_left (ih (by omega) (by omega))
    have h2 := Nat.dvd_sub hn hd'
    rw [show n-(n-1-j) = j+1 by omega] at h2
    exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)

theorem inside (r p e : ℕ) (hr : 0 < r) (h6 : r % 6 = 0)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hn : p ∣ 2^r+2)
    (hd : p^e ∣ D r) : p^e ∣ 2^r+2 := by
  have h5 : 5 < 2^r := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ r by omega)
    omega
  have hmem : 5 ∈ band r := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr
    ⟨by decide,h5⟩,five_coprime r h6⟩
  have hdc : p^e ∣ (2^r+2).choose 5 := dvd_trans hd (Finset.gcd_dvd hmem)
  have h := avoid_small p (2^r+2) 4 hp hn (by omega) (by omega)
  have hmul := dvd_mul_of_dvd_left hdc 5
  rw [← Nat.add_one_mul_choose_eq (2^r+1) 4] at hmul
  exact ((hp.coprime_iff_not_dvd.mpr h).pow_left e).dvd_of_dvd_mul_right hmul

theorem three_mod (r : ℕ) (h6 : r % 6 = 0) : (2^r+2)%9 = 3 := by
  rw [show r=6*(r/6) by omega, pow_mul, Nat.add_mod, Nat.pow_mod, show (2^6)%9=1 by decide, one_pow]
  decide

theorem reduction (r : ℕ) (hr : 0 < r) (h6 : r%6=0) :
    D r = 2^(r+2)+8 ↔ ∃ k ∈ band r, ¬3 ∣ (2^r+1).choose (k-1) := by
  have h3 := three_mod r h6
  have h3d : 3 ∣ 2^r+2 := by omega
  have h4 : 2^(r+2)+8 = (2^r+2)*4 := by ring
  obtain ⟨s,hs,he⟩ : ∃ s, 1 ≤ s ∧ r=s+2 := ⟨r-2, by omega, by omega⟩
  have rel (k : ℕ) (hk : k ∈ band r) :
      9 ∣ (2^r+2).choose k ↔ 3 ∣ (2^r+1).choose (k-1) := by
    obtain ⟨hm,hcop⟩ := Finset.mem_filter.mp hk
    have hnot : ¬ 3 ∣ k := Nat.prime_three.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left h3d hcop)
    obtain ⟨t, rfl⟩ : ∃ t, k=t+1 := ⟨k-1, by have := (Finset.mem_Ioo.mp hm).1; omega⟩
    rw [Nat.add_sub_cancel]
    obtain ⟨u,hu⟩ := h3d
    have hnu : ¬3 ∣ u := by omega
    have eq : (2^r+2).choose (t+1)*(t+1) = 3*u*(2^r+1).choose t := by
      rw [← hu]; exact (Nat.add_one_mul_choose_eq _ _).symm
    constructor
    · intro hd
      have hd' := dvd_mul_of_dvd_left hd (t+1)
      rw [eq, mul_assoc] at hd'
      have : 3 ∣ u*(2^r+1).choose t := (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hd')
      exact (Nat.prime_three.dvd_mul.mp this).resolve_left hnu
    · intro hd
      apply ((Nat.prime_three.coprime_iff_not_dvd.mpr hnot).pow_left 2).dvd_of_dvd_mul_right
      rw [eq, mul_assoc]
      exact mul_dvd_mul (dvd_refl 3) (dvd_mul_of_dvd_right hd u)
  constructor
  · intro hh
    by_contra! h
    have hd : 9 ∣ D r := Finset.dvd_gcd (fun k hk => (rel k hk).mpr (h k hk))
    rw [hh,h4] at hd
    omega
  · rintro ⟨k,hk,hn⟩
    have h9 : ¬9 ∣ D r := fun h => hn ((rel k hk).mp (dvd_trans h (Finset.gcd_dvd hk)))
    apply Nat.dvd_antisymm _ (by rw [he]; exact band_lower s)
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hd
    by_cases he0 : e=0
    · simp [he0]
    by_cases hp2 : p=2
    · subst p
      have he3 : e ≤ 3 := by
        by_contra! h
        have h16 := dvd_trans (Nat.pow_dvd_pow 2 (show 4 ≤ e by omega)) hd
        rw [he] at h16
        exact band_two s hs h16
      exact dvd_trans (Nat.pow_dvd_pow 2 he3)
        (dvd_add (Nat.pow_dvd_pow 2 (by omega : 3 ≤ r+2)) (dvd_refl 8))
    have hpn : p ∣ 2^r+2 := by
      by_contra h
      exact outside r p hr h6 hp (by have := hp.two_le; omega) h
        (dvd_trans (dvd_pow_self _ he0) hd)
    rw [h4]
    apply dvd_mul_of_dvd_left
    by_cases hp3 : p=3
    · subst p
      have he1 : e ≤ 1 := by
        by_contra! h
        exact h9 (dvd_trans (Nat.pow_dvd_pow 3 (show 2 ≤ e by omega)) hd)
      simpa [show e = 1 by omega] using h3d
    exact inside r p e hr h6 hp (by have := hp.two_le; rcases hp.eq_two_or_odd with h|h <;> omega) hpn hd

theorem central_band_iff (r : ℕ) (hr : 0 < r) (h6 : r%6=0) :
    let n := 2^r + 2
    let P := sSup {m : ℕ | m ≤ n ∧ IsPrimePow m}
    ((Finset.Ioo (n-P) (n-(n-P))).filter (Nat.Coprime n)).gcd (n.choose ·) =
      2^(r+2)+8 ↔ ∃ k ∈ band r, ¬3 ∣ (2^r+1).choose (k-1) := by
  dsimp only
  rw [threshold r hr h6, Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  exact reduction r hr h6

-- A finite comparison is a certificate about all exponents in a residue class.
def digitsOK : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | d+1, m, b => decide (b%3 ≤ m%3) && digitsOK d (m/3) (b/3)

theorem digits_valid (d m b z : ℕ) (hb : b < 3^d) (hz : m ≡ z [MOD 3^d])
    (ht : digitsOK d z b = true) : ¬3 ∣ m.choose b := by
  induction d generalizing m b z with
  | zero =>
    have : b = 0 := by simpa using hb
    simp [this]
  | succ d ih =>
    rw [pow_succ'] at hb hz
    simp only [digitsOK, Bool.and_eq_true, decide_eq_true_eq] at ht
    have hlow : m % 3 = z % 3 := hz.of_dvd (dvd_mul_right _ _)
    have hhigh : m/3 ≡ z/3 [MOD 3^d] := by
      unfold Nat.ModEq at hz ⊢
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, hz]
    have hd := ih (m/3) (b/3) (z/3) (by omega) hhigh ht.2
    have hn : ¬3 ∣ (m%3).choose (b%3) := by
      have hsmall : ∀ i j : Fin 3, j.val ≤ i.val → ¬3 ∣ i.val.choose j.val := by decide
      exact hsmall ⟨_,Nat.mod_lt m (by decide)⟩ ⟨_,Nat.mod_lt b (by decide)⟩
        (show b%3 ≤ m%3 by rw [hlow]; exact ht.1)
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    intro h
    have hdiv : 3 ∣ (m%3).choose (b%3) * (m/3).choose (b/3) := by
      rw [Nat.dvd_iff_mod_eq_zero,
        ← show m.choose b % 3 = _ from
          Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3) (n := m) (k := b)]
      exact Nat.dvd_iff_mod_eq_zero.mp h
    exact (Nat.prime_three.dvd_mul.mp hdiv).elim hn hd

theorem periodic (a t k : ℕ) (_ht : 0 < t) (hp : 64^t ≡ 1 [MOD k]) :
    64^a ≡ 64^(a%t) [MOD k] := by
  have he := (hp.pow (a/t)).mul_left (64^(a%t))
  rw [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at he
  exact he

theorem coprime_period (a t k : ℕ) (ht : 0 < t) (hp : 64^t ≡ 1 [MOD k])
    (hc : ∀ b : Fin t, Nat.gcd ((64^b.val+2)%k) k = 1) : Nat.Coprime (64^a+2) k := by
  have hex : (64^a+2)%k = (64^(a%t)+2)%k := (periodic a t k ht hp).add_right 2
  have h := hc ⟨a%t, Nat.mod_lt a ht⟩
  change Nat.gcd ((64^(a%t)+2)%k) k = 1 at h
  rw [← hex, ← Nat.gcd_rec, Nat.gcd_comm] at h
  exact h

def keys : List ℕ := [19,29,91,163,245,739,811,1459]

theorem coprime_keys (a k : ℕ) (hk : k ∈ keys) : Nat.Coprime (64^a+2) k := by
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact coprime_period a 3 _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact coprime_period a 14 _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact coprime_period a 2 _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact coprime_period a 27 _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact coprime_period a 14 _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact coprime_period a 41 _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact coprime_period a 45 _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact coprime_period a 81 _ (by decide) (by decide +kernel) (by decide +kernel)

def ok (b : ℕ) :=
  keys.any (fun k => decide (k < 64^b) && digitsOK 7 (64^b+1) (k-1))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8000 in
theorem certificate : ∀ b : Fin 243,
    b.val ∉ ([0,81,166,198] : List ℕ) → ok b.val = true := by decide +kernel

theorem keys_carry (a : ℕ) (h : a % 243 ∉ ([0,81,166,198] : List ℕ)) :
    ∃ k ∈ band (6*a), ¬3 ∣ (2^(6*a)+1).choose (k-1) := by
  have hu : ok (a%243) = true := certificate ⟨a%243,Nat.mod_lt _ (by decide)⟩ h
  obtain ⟨k,hk,hv⟩ := List.any_eq_true.mp hu
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
  have hbound : ∀ k ∈ keys, 2 < k ∧ k-1 < 3^7 := by decide
  have he : 2^(6*a) = 64^a := by rw [pow_mul, show 2^6=64 by decide]
  refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨(hbound k hk).1,?_⟩,?_⟩,?_⟩
  · rw [he]; exact lt_of_lt_of_le hv.1 (Nat.pow_le_pow_right (by decide) (Nat.mod_le _ _))
  · rw [he]; exact coprime_keys a k hk
  · rw [he]
    exact digits_valid 7 _ _ (64^(a%243)+1) (hbound k hk).2
      ((periodic a 243 (3^7) (by decide) (by decide +kernel)).add_right 1) hv.2

def more : List ℕ := [2197,2269,2917,4375,6571,6643,7291,8749,19685]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
theorem more_coprime (a k : ℕ) (hk : k ∈ more) : Nat.Coprime (64^a+2) k := by
  simp only [more,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact coprime_period a 338 _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact coprime_period a 378 _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact coprime_period a 162 _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact coprime_period a 250 _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact coprime_period a 219 _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact coprime_period a 6 _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact coprime_period a 1738 _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact coprime_period a 8 _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact coprime_period a 70 _ (by decide) (by decide +kernel) (by decide +kernel)

def exceptional : List ℕ := [0,409,2916,5346,5832,6156,6516]

def moreOK (b : ℕ) :=
  more.any (fun k => decide (k < 64^b) && digitsOK 10 ((64^b+1)%59049) (k-1))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem cover_more : ∀ t : Fin 27, ∀ i ∈ ([0,81,166,198] : List ℕ),
    243*t.val+i ∉ exceptional → moreOK (243*t.val+i) = true := by decide +kernel

theorem more_carry (a : ℕ) (h : a % 6561 ∉ exceptional) :
    ∃ k ∈ band (6*a), ¬3 ∣ (2^(6*a)+1).choose (k-1) := by
  by_cases hfirst : a%243 ∉ ([0,81,166,198] : List ℕ)
  · exact keys_carry a hfirst
  push Not at hfirst
  let b := a%6561
  have hb : b < 6561 := Nat.mod_lt _ (by decide)
  have heq : 243*(b/243)+a%243 = b := by
    have hmod : b%243 = a%243 := Nat.mod_mod_of_dvd _ (by decide : 243 ∣ 6561)
    rw [← hmod, Nat.div_add_mod]
  have hv' := cover_more ⟨b/243,by omega⟩ _ hfirst
  change 243*(b/243)+a%243 ∉ exceptional → moreOK (243*(b/243)+a%243) = true at hv'
  rw [heq] at hv'
  obtain ⟨k,hk,hv⟩ := List.any_eq_true.mp (hv' h)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
  have hbound : ∀ k ∈ more, 2 < k ∧ k-1 < 3^10 := by decide
  have he : 2^(6*a) = 64^a := by rw [pow_mul, show 2^6=64 by decide]
  refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨(hbound k hk).1,?_⟩,?_⟩,?_⟩
  · rw [he]; exact lt_of_lt_of_le hv.1 (Nat.pow_le_pow_right (by decide) (Nat.mod_le _ _))
  · rw [he]; exact more_coprime a k hk
  · rw [he]
    have hm : 64^a+1 ≡ (64^b+1)%59049 [MOD 3^10] := by
      have hh := (periodic a 6561 (3^10) (by decide) (by decide +kernel)).add_right 1
      change (64^a+1)%59049 = ((64^b+1)%59049)%59049
      rw [Nat.mod_mod]
      exact hh
    exact digits_valid 10 _ _ _ (hbound k hk).2 hm hv.2

theorem covered (r : ℕ) (hr : 0 < r) (h6 : r%6=0) (h : r/6 % 6561 ∉ exceptional) :
    let n := 2^r + 2
    let P := sSup {m : ℕ | m ≤ n ∧ IsPrimePow m}
    ((Finset.Ioo (n-P) (n-(n-P))).filter (Nat.Coprime n)).gcd (n.choose ·) =
      2^(r+2)+8 := by
  apply (central_band_iff r hr h6).mpr
  have hc := more_carry (r/6) h
  rw [show 6*(r/6) = r by omega] at hc
  exact hc

theorem conditional_coprime (a t k d e : ℕ) (ht : 0 < t) (hdt : d ∣ t)
    (hp : 64^t ≡ 1 [MOD k])
    (hc : ∀ b : Fin t, b.val % d ≠ e → Nat.gcd ((64^b.val+2)%k) k = 1)
    (h : a % d ≠ e) : Nat.Coprime (64^a+2) k := by
  have hex : (64^a+2)%k = (64^(a%t)+2)%k := (periodic a t k ht hp).add_right 2
  have h' := hc ⟨a%t, Nat.mod_lt a ht⟩ (by
    change a % t % d ≠ e
    rwa [Nat.mod_mod_of_dvd a hdt])
  change Nat.gcd ((64^(a%t)+2)%k) k = 1 at h'
  rw [← hex, ← Nat.gcd_rec, Nat.gcd_comm] at h'
  exact h'

theorem extra_carry (a b k : ℕ) (heq : a%6561 = b)
    (hb : 2 < k ∧ k < 64^b ∧ k-1 < 3^10)
    (hv : digitsOK 10 ((64^b+1)%59049) (k-1) = true)
    (hc : Nat.Coprime (64^a+2) k) :
    ∃ k ∈ band (6*a), ¬3 ∣ (2^(6*a)+1).choose (k-1) := by
  have he : 2^(6*a) = 64^a := by rw [pow_mul, show 2^6=64 by decide]
  refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb.1,?_⟩,?_⟩,?_⟩
  · rw [he]; exact lt_of_lt_of_le hb.2.1
      (Nat.pow_le_pow_right (by decide) (show b ≤ a by rw [← heq]; exact Nat.mod_le _ _))
  · rw [he]; exact hc
  · rw [he]
    have hm : 64^a+1 ≡ (64^b+1)%59049 [MOD 3^10] := by
      have hh := (periodic a 6561 (3^10) (by decide) (by decide +kernel)).add_right 1
      rw [heq] at hh
      change (64^a+1)%59049 = ((64^b+1)%59049)%59049
      rw [Nat.mod_mod]
      exact hh
    exact digits_valid 10 _ _ _ hb.2.2 hm hv

def remaining (a : ℕ) : Prop :=
  a%6561 = 0 ∨
  (a%6561 = 409 ∧ a%5 = 1) ∨
  (a%6561 = 2916 ∧ a%193 = 161) ∨
  (a%6561 = 5346 ∧ a%5 = 1) ∨
  (a%6561 = 5832 ∧ a%193 = 161) ∨
  (a%6561 = 6156 ∧ a%7 = 6) ∨
  (a%6561 = 6516 ∧ a%41 = 7)

set_option maxHeartbeats 1400000 in
theorem final_carry (a : ℕ) (h : ¬remaining a) :
    ∃ k ∈ band (6*a), ¬3 ∣ (2^(6*a)+1).choose (k-1) := by
  by_cases hh : a%6561 ∈ exceptional
  · simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false] at hh
    unfold remaining at h
    rcases hh with hx|hx|hx|hx|hx|hx|hx
    · exact absurd (Or.inl hx) h
    · have hne : a%5 ≠ 1 := by
        intro ha
        apply h
        right; left; exact ⟨hx,ha⟩
      exact extra_carry a 409 11 hx (by decide +kernel) (by decide +kernel)
        (conditional_coprime a 5 11 5 1 (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hne)
    · have hne : a%193 ≠ 161 := by
        intro ha
        apply h
        right; right; left; exact ⟨hx,ha⟩
      exact extra_carry a 2916 6563 hx (by decide +kernel) (by decide +kernel)
        (conditional_coprime a 193 6563 193 161 (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hne)
    · have hne : a%5 ≠ 1 := by
        intro ha
        apply h
        right; right; right; left; exact ⟨hx,ha⟩
      exact extra_carry a 5346 2189 hx (by decide +kernel) (by decide +kernel)
        (conditional_coprime a 165 2189 5 1 (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hne)
    · have hne : a%193 ≠ 161 := by
        intro ha
        apply h
        right; right; right; right; left; exact ⟨hx,ha⟩
      exact extra_carry a 5832 6563 hx (by decide +kernel) (by decide +kernel)
        (conditional_coprime a 193 6563 193 161 (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hne)
    · have hne : a%7 ≠ 6 := by
        intro ha
        apply h
        right; right; right; right; right; left; exact ⟨hx,ha⟩
      exact extra_carry a 6156 731 hx (by decide +kernel) (by decide +kernel)
        (conditional_coprime a 28 731 7 6 (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hne)
    · have hne : a%41 ≠ 7 := by
        intro ha
        apply h
        right; right; right; right; right; right; exact ⟨hx,ha⟩
      exact extra_carry a 6516 83 hx (by decide +kernel) (by decide +kernel)
        (conditional_coprime a 41 83 41 7 (by decide) (by decide)
          (by decide +kernel) (by decide +kernel) hne)
  · exact more_carry a hh

theorem central_band (r : ℕ) (hr : 0 < r) (h6 : r%6=0) (h : ¬remaining (r/6)) :
    let n := 2^r + 2
    let P := sSup {m : ℕ | m ≤ n ∧ IsPrimePow m}
    ((Finset.Ioo (n-P) (n-(n-P))).filter (Nat.Coprime n)).gcd (n.choose ·) =
      2^(r+2)+8 := by
  apply (central_band_iff r hr h6).mpr
  have hc := final_carry (r/6) h
  rw [show 6*(r/6) = r by omega] at hc
  exact hc

def single (a j : ℕ) : Bool :=
  let k := 3^j+2
  ((Nat.powMod 64 a 1162261467) / 3^j % 3 != 0) &&
    Nat.gcd ((Nat.powMod 64 a k + 2) % k) k == 1

def test (a : ℕ) :=
  [10,11,12,13,14,15,16,17,18].any (single a)

def narrow (a : ℕ) : Bool :=
  (a%6561 == 0) ||
  (a%6561 == 409 && a%5 == 1) ||
  (a%6561 == 2916 && a%193 == 161) ||
  (a%6561 == 5346 && a%5 == 1) ||
  (a%6561 == 5832 && a%193 == 161) ||
  (a%6561 == 6156 && a%7 == 6) ||
  (a%6561 == 6516 && a%41 == 7)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem narrow_check : ∀ t : Fin 1024, ∀ b ∈ exceptional,
    let a := 6561*t.val + b
    a = 0 ∨ narrow a = false ∨ test a = true := by decide +kernel

theorem single_carry (a j : ℕ) (ha : 5 ≤ a) (hj : j ≤ 18) (hc : single a j = true) :
    ∃ k ∈ band (6*a), ¬3 ∣ (2^(6*a)+1).choose (k-1) := by
  simp only [single,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,Nat.powMod_def] at hc
  have hcp := hc.2
  rw [Nat.mod_add_mod,← Nat.gcd_rec,Nat.gcd_comm] at hcp
  have hmod : 64^a / 3^j % 3 ≠ 0 := by
    have hn := hc.1
    rw [← Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (show 3^j*3 ∣ 1162261467 by
        rw [← pow_succ]
        exact Nat.pow_dvd_pow 3 (show j+1 ≤ 19 by omega)),
      Nat.mod_mul_right_div_self] at hn
    exact hn
  have hb : ¬ 3 ∣ (64^a).choose (3^j) := by
    rw [Nat.dvd_iff_mod_eq_zero,
      (show ((64:ℕ)^a).choose (3^j)%3 = (64:ℕ)^a / 3^j % 3 from beyond 3 (64^a) j Nat.prime_three)]
    exact hmod
  have hn : ¬ 3 ∣ 64^a+1 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod,show 64%3=1 by decide,one_pow]
    decide
  have he : 2^(6*a) = 64^a := by rw [pow_mul, show 2^6=64 by decide]
  have hk : 3^j+2 < 64^a := by
    have h1 := Nat.pow_le_pow_right (show 0 < 3 by decide) hj
    have h2 := Nat.pow_le_pow_right (show 0 < 64 by decide) ha
    omega
  refine ⟨3^j+2, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by have : 0 < (3:ℕ)^j := pow_pos (by decide) _; omega,he.symm ▸ hk⟩,?_⟩,?_⟩
  · rw [he]; exact hcp
  · rw [he,show (3:ℕ)^j+2-1=3^j+1 from rfl]
    intro hd
    have hmul := dvd_mul_of_dvd_left hd (3^j+1)
    rw [← Nat.add_one_mul_choose_eq] at hmul
    exact (Nat.prime_three.dvd_mul.mp hmul).elim hn hb

theorem checked_range (r : ℕ) (hr : 0 < r) (h6 : r%6=0)
    (hrange : r < 40310784) :
    let n := 2^r + 2
    let P := sSup {m : ℕ | m ≤ n ∧ IsPrimePow m}
    ((Finset.Ioo (n-P) (n-(n-P))).filter (Nat.Coprime n)).gcd (n.choose ·) =
      2^(r+2)+8 := by
  by_cases h : remaining (r/6)
  · let a := r/6
    have hrem : a%6561 ∈ exceptional := by
      change remaining a at h
      simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false]
      unfold remaining at h
      omega
    have ha : 5 ≤ a := by
      have : 0 < a := by unfold a; omega
      simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false] at hrem
      omega
    have hx : narrow a = true := by
      change remaining a at h
      simpa only [narrow,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,remaining,or_assoc] using h
    have he : r=6*a := by unfold a; omega
    have hv := narrow_check ⟨a/6561,by omega⟩ _ hrem
    change 6561*(a/6561)+a%6561 = 0 ∨ narrow (6561*(a/6561)+a%6561) = false ∨
      test (6561*(a/6561)+a%6561) = true at hv
    rw [Nat.div_add_mod,hx] at hv
    have ht := (hv.resolve_left (by omega)).resolve_left (by decide)
    obtain ⟨j,hj,hc⟩ := List.any_eq_true.mp ht
    have hbound : ∀ i ∈ ([10,11,12,13,14,15,16,17,18] : List ℕ), i ≤ 18 := by decide
    apply (central_band_iff r hr h6).mpr
    rw [he]; exact single_carry a j ha (hbound j hj) hc
  · exact central_band r hr h6 h

-- If a common divisor exists, raising the congruence 64^a = k-2 to t
-- would give a common divisor of the two small certificate residues.
theorem exclude (a k t : ℕ) (hk : 2 ≤ k) (h1 : Nat.powMod 64 t k = 1)
    (h2 : Nat.gcd (Nat.powMod (k-2) t k + (k-1)) k = 1) :
    Nat.Coprime (64^a+2) k := by
  let d := Nat.gcd (64^a+2) k
  have hd : d ∣ k := Nat.gcd_dvd_right _ _
  have he : d ∣ 64^a+2 := Nat.gcd_dvd_left _ _
  have hbase : 64^a ≡ k-2 [MOD d] := by
    apply Nat.ModEq.add_right_cancel' 2
    rw [Nat.sub_add_cancel hk]
    exact (Nat.dvd_iff_mod_eq_zero.mp he).trans (Nat.dvd_iff_mod_eq_zero.mp hd).symm
  rw [Nat.powMod_def] at h1 h2
  have hpow : 64^t ≡ 1 [MOD k] := by
    unfold Nat.ModEq
    rw [h1,Nat.mod_eq_of_lt (by omega : 1 < k)]
  have hmod := hbase.symm.pow t
  rw [← pow_mul, mul_comm a t, pow_mul] at hmod
  have hmod' := hmod.trans ((hpow.of_dvd hd).pow a)
  rw [one_pow] at hmod'
  have hn : (k-2)^t % k ≡ 1 [MOD d] := by
    unfold Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ hd]
    exact hmod'
  have hz := hn.add_right (k-1)
  rw [show 1+(k-1)=k by omega] at hz
  have hd' : d ∣ (k-2)^t % k + (k-1) :=
    Nat.dvd_iff_mod_eq_zero.mpr (hz.trans (show k ≡ 0 [MOD d] from
      Nat.dvd_iff_mod_eq_zero.mp hd))
  have h := Nat.dvd_gcd hd' hd
  rw [h2] at h
  exact Nat.eq_one_of_dvd_one h

def freeDigits : List ℕ := [13,15,19,20,21,29,31,34,38,40,41,51,69]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem free_digits_coprime (a j : ℕ) (h : j ∈ freeDigits) :
    Nat.Coprime (64^a+2) (3^j+2) := by
  simp only [freeDigits,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show (3:ℕ)^13+2=1594325 by decide +kernel]
    exact (exclude a 1594325 159430 (by decide) (by decide +kernel) (by decide +kernel))
  · rw [show (3:ℕ)^15+2=14348909 by decide +kernel]
    exact (exclude a 14348909 7174454 (by decide) (by decide +kernel) (by decide +kernel))
  · rw [show (3:ℕ)^19+2=109513*10613 by decide +kernel]
    exact Nat.Coprime.mul_right (exclude a 109513 376 (by decide) (by decide +kernel) (by decide +kernel))
      (exclude a 10613 5306 (by decide) (by decide +kernel) (by decide +kernel))
  · rw [show (3:ℕ)^20+2=3486784403 by decide +kernel]
    exact (exclude a 3486784403 72638881 (by decide) (by decide +kernel) (by decide +kernel))
  · rw [show (3:ℕ)^21+2=10460353205 by decide +kernel]
    exact (exclude a 10460353205 612074 (by decide) (by decide +kernel) (by decide +kernel))
  · rw [show (3:ℕ)^29+2=68630377364885 by decide +kernel]
    exact (exclude a 68630377364885 130724528314 (by decide) (by decide +kernel) (by decide +kernel))
  · rw [show (3:ℕ)^31+2=617673396283949 by decide +kernel]
    exact (exclude a 617673396283949 74546789206582 (by decide) (by decide +kernel) (by decide +kernel))
  · rw [show (3:ℕ)^34+2=138710051*120230521 by decide +kernel]
    exact Nat.Coprime.mul_right (exclude a 138710051 5475396 (by decide) (by decide +kernel) (by decide +kernel))
      (exclude a 120230521 5009605 (by decide) (by decide +kernel) (by decide +kernel))
  · rw [show (3:ℕ)^38+2=693107*1948980053113 by decide +kernel]
    exact Nat.Coprime.mul_right (exclude a 693107 5436 (by decide) (by decide +kernel) (by decide +kernel))
      (exclude a 1948980053113 1691806415 (by decide) (by decide +kernel) (by decide +kernel))
  · rw [show (3:ℕ)^40+2=10387538177*1170408739 by decide +kernel]
    exact Nat.Coprime.mul_right (exclude a 10387538177 649221136 (by decide) (by decide +kernel) (by decide +kernel))
      (exclude a 1170408739 195068123 (by decide) (by decide +kernel) (by decide +kernel))
  · rw [show (3:ℕ)^41+2=36472996377170786405 by decide +kernel]
    exact (exclude a 36472996377170786405 14454139075348250 (by decide) (by decide +kernel) (by decide +kernel))
  · rw [show (3:ℕ)^51+2=203644236193*10575766853693 by decide +kernel]
    exact Nat.Coprime.mul_right (exclude a 203644236193 1881299571 (by decide) (by decide +kernel) (by decide +kernel))
      (exclude a 10575766853693 5287883426846 (by decide) (by decide +kernel) (by decide +kernel))
  · rw [show (3:ℕ)^69+2=86274470846649523871213555*9671287 by decide +kernel]
    exact Nat.Coprime.mul_right (exclude a 86274470846649523871213555 4437987182411617582098 (by decide) (by decide +kernel) (by decide +kernel))
      (exclude a 9671287 43105 (by decide) (by decide +kernel) (by decide +kernel))

theorem free_carry (a j : ℕ) (ha : 20 ≤ a) (hj : j ∈ freeDigits)
    (hmod : 64^a / 3^j % 3 ≠ 0) :
    ∃ k ∈ band (6*a), ¬3 ∣ (2^(6*a)+1).choose (k-1) := by
  have hcp := free_digits_coprime a j hj
  have hj' : j ≤ 69 := (by decide : ∀ i ∈ freeDigits, i ≤ 69) _ hj
  have hb : ¬ 3 ∣ (64^a).choose (3^j) := by
    rw [Nat.dvd_iff_mod_eq_zero,
      (show ((64:ℕ)^a).choose (3^j)%3 = (64:ℕ)^a / 3^j % 3 from beyond 3 (64^a) j Nat.prime_three)]
    exact hmod
  have hn : ¬ 3 ∣ 64^a+1 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod,show 64%3=1 by decide,one_pow]
    decide
  have he : 2^(6*a) = 64^a := by rw [pow_mul, show 2^6=64 by decide]
  have hk : 3^j+2 < 64^a := by
    have h1 := Nat.pow_le_pow_right (show 0 < 3 by decide) hj'
    have h2 := Nat.pow_le_pow_right (show 0 < 64 by decide) ha
    exact lt_of_le_of_lt (Nat.add_le_add_right h1 2) (lt_of_lt_of_le (by decide +kernel : (3:ℕ)^69+2 < 64^20) h2)
  refine ⟨3^j+2, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by have : 0 < (3:ℕ)^j := pow_pos (by decide) _; omega,he.symm ▸ hk⟩,?_⟩,?_⟩
  · rw [he]; exact hcp
  · rw [he,show (3:ℕ)^j+2-1=3^j+1 from rfl]
    intro hd
    have hmul := dvd_mul_of_dvd_left hd (3^j+1)
    rw [← Nat.add_one_mul_choose_eq] at hmul
    exact (Nat.prime_three.dvd_mul.mp hmul).elim hn hb


def residual (r : ℕ) : Prop :=
  40310784 ≤ r ∧ remaining (r/6) ∧ ∀ j ∈ freeDigits, 2^r / 3^j % 3 = 0

theorem outside_residual (r : ℕ) (hr : 0 < r) (h6 : r%6=0) (h : ¬residual r) :
    let n := 2^r + 2
    let P := sSup {m : ℕ | m ≤ n ∧ IsPrimePow m}
    ((Finset.Ioo (n-P) (n-(n-P))).filter (Nat.Coprime n)).gcd (n.choose ·) =
      2^(r+2)+8 := by
  by_cases hb : r < 40310784
  · exact checked_range r hr h6 hb
  by_cases he : remaining (r/6)
  · have hh : ¬∀ j ∈ freeDigits, 2^r/3^j%3=0 := fun hz => h ⟨by omega,he,hz⟩
    push Not at hh
    obtain ⟨j,hj,hd⟩ := hh
    have eq : 2^r = 64^(r/6) := by
      conv => lhs; rw [show r = 6*(r/6) by omega, pow_mul, show 2^6=64 by decide]
    rw [eq] at hd
    have hu := free_carry (r/6) j (by omega) hj hd
    rw [show 6*(r/6)=r by omega] at hu
    exact (central_band_iff r hr h6).mpr hu
  · exact central_band r hr h6 he

-- The left side is the original statement. The right side is still open.
theorem exact_reduction : (by
  classical
  exact
    let P := fun n : ℕ => sSup {m : ℕ | m ≤ n ∧ IsPrimePow m}
    let D := fun n : ℕ => ((Finset.Ioo (n-P n) (n-(n-P n))).filter (Nat.Coprime n)).gcd (n.choose ·)
    ∀ r : ℕ, 0 < r → r % 6 = 0 → D (2^r + 2) = 2^(r+2)+8) ↔
    ∀ r : ℕ, 0 < r → r % 6 = 0 → residual r →
      ∃ k ∈ band r, ¬3 ∣ (2^r+1).choose (k-1) := by
  constructor
  · intro h r hr h6 _
    exact (central_band_iff r hr h6).mp (h r hr h6)
  · intro h
    dsimp only
    intro r hr h6
    by_cases hc : residual r
    · exact (central_band_iff r hr h6).mpr (h r hr h6 hc)
    · exact outside_residual r hr h6 hc

end CentralBand
