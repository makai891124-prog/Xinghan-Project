import Example22028

namespace Xinghan

def LocalGRH (N : ℕ) : Prop :=
  ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

def target (extra : ℕ → ℕ → Prop) : Prop :=
  ∀ j : ℕ, 3 ≤ j → ∀ K : ℕ, ∃ N : ℕ, NeZero N ∧ K ≤ N ∧ j ^ 3 < N ∧ 4 ∣ N ∧
    Real.exp 10 < (N : ℝ) ∧ LocalGRH N ∧
      (∀ p ∈ windows N j, ¬ (N-p).Prime) ∧ extra N j

/-- The full prepared statement, kept as a proposition, not a new assumption. -/
def Prepared : Prop := (by
  classical
  exact
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
    let primes := fun (N j : ℕ) => (Finset.range N).filter (fun p =>
      Nat.Prime p ∧ N ≤ j * p ∧ j * p ≤ (j - 1) * N)
    let semis := fun (N j : ℕ) => (primes N j).filter (fun p =>
      ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ N < r ^ 3 ∧ r * s = N - p)
    let upper := fun (N j : ℕ) (w : ℕ →₀ ℚ) =>
      ∑ p ∈ primes N j, (∑ d ∈ (N - p).divisors, w d) ^ 2
    ∀ j : ℕ, 3 ≤ j → ∀ K : ℕ, ∃ (N : ℕ) (_ : NeZero N),
      K ≤ N ∧ j ^ 3 < N ∧ 4 ∣ N ∧ Real.exp 10 < (N : ℝ) ∧ localGRH N ∧
      ∃ w : ℕ →₀ ℚ, w 1 = 1 ∧
        (∀ d ∈ w.support, d ^ 2 ≤ N ∧ Squarefree d ∧ ∀ r ∈ d.primeFactors, r ^ 3 ≤ N) ∧
        upper N j w < (↑(semis N j).card : ℚ) + 2)

theorem necessary : Prepared → target (fun _ _ => True) := by
  intro h j hj K
  obtain ⟨N,hn,hk,hjN,h4,hsize,hgrh,w,h1,hw,he⟩ := h j hj K
  have hc : certificate N j := ⟨w, ⟨h1,hw⟩,he⟩
  exact ⟨N,hn,hk,hjN,h4,hsize,hgrh,noPairOfCertificate N j hj hjN h4 hc, trivial⟩

theorem sufficient : target (fun N j => affordable N (windows N j)) → Prepared := by
  intro h
  unfold Prepared
  intro localGRH primes semis upper j hj K
  obtain ⟨N,hn,hk,hjN,h4,hsize,hgrh,hfree,hbud⟩ := h j hj K
  obtain ⟨w,h1,hw,he⟩ := (certificateByPatterns N j hj hjN h4 hbud).mpr hfree
  exact ⟨N,hn,hk,hjN,h4,hsize,hgrh,w,h1,hw,he⟩

/-- The set of admissible weights is nonempty, including in the numerical example. -/
theorem unitAllowed (N : ℕ) (hn : 0 < N) : allowed N (Finsupp.single 1 1) := by
  constructor
  · simp
  · intro d hd
    have he : d = 1 := by simpa using hd
    subst d
    simp [Nat.one_le_iff_ne_zero.mpr hn.ne']

end Xinghan
