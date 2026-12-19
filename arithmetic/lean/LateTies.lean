import LateRanks

namespace Xinghan.Late
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate PrimeRows Finset Filter
open scoped Classical

variable {p q r m x y z a b t N B H : ℕ} {c θ C : ℝ}

/-- At equal first rank p, r→m and s→n. Write m=n+d, q=r-m. -/
theorem direct_tie (f : First r m) (g : First a b)
    (k : r+m=a+b) (u : b < m) :
    Fall a m ↔ (r-m+(m-b)).Prime ∧ (r+m+(m-b)).Prime := by
  have := f.2.1.1
  have := g.2.1.1
  rw [← ray_iff (by omega : 2 < a), Ray,show r-m+(m-b)=a-m by omega,
    show r+m+(m-b)=a+m by omega]
  exact ⟨fun z => ⟨z.2.2,z.2.1⟩,fun h => ⟨by omega,h.2,h.1⟩⟩

theorem no_reflection (f : First r m) (g : First a b)
    (k : r+m=a+b) (u : b < m) (h : Fall a m) : ¬(r+m-(m-b)).Prime := by
  obtain ⟨w,_⟩ := (direct_tie f g k u).mp h
  have := f.2.1.1
  intro t
  have e : Ray r b :=
    ⟨by omega,by rwa [show r+b=r+m-(m-b) by omega],by rwa [show r-b=r-m+(m-b) by omega]⟩
  have := (first_iff.mp g).2.2 r e
  omega

theorem three_progression (v : 3 < q) (j : q.Prime)
    (w : (q+t).Prime) (e : (q+t+t).Prime) : t%6=0 := by
  have odd := j.eq_two_or_odd.resolve_left (by omega)
  have odd' := w.eq_two_or_odd.resolve_left (by omega)
  have non (x : ℕ) (l : 3 < x) (a : x.Prime) : x%3≠0 := by
    intro b
    have := (Nat.dvd_prime a).mp (Nat.dvd_of_mod_eq_zero b)
    omega
  have A := non _ v j
  have B := non _ (by omega : 3 < q+t) w
  have D := non _ (by omega : 3 < q+t+t) e
  rw [Nat.add_mod] at B
  rw [Nat.add_mod, Nat.add_mod q t] at D
  have aq : q%3=1 ∨ q%3=2 := by omega
  have at' : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rcases at' with h|h|h
  · omega
  · rcases aq with a|a <;> simp [a,h] at B D
  · rcases aq with a|a <;> simp [a,h] at B D

theorem mod_six (f : First r m) (g : First a b)
    (k : r+m=a+b) (u : b < m) (h : Fall a m) (v : 3 < r-m) : (m-b)%6=0 := by
  obtain ⟨j,_⟩ := (direct_tie f g k u).mp h
  have w : (r-m+(m-b)+(m-b)).Prime := by
    rw [show r-m+(m-b)+(m-b)=a-b by omega]
    exact g.2.1.2.2
  exact three_progression v f.2.1.2.2 j w

/-- A direct witness joins the tied roots by the first parent of b. -/
theorem direct_link (f : First r m) (g : First a b)
    (k : r+m=a+b) (u : b < m) (h : Fall a m) : Tie a :=
  ⟨r,m,a,b,f,g,u.ne',k,.down (edge g.2.1) le_rfl (.up h le_rfl .stop)⟩

/-- Either the prime 3 intervenes or the displacement is a multiple of 6. -/
theorem tie_gap (f : First r m) (g : First a b)
    (k : r+m=a+b) (u : b < m) (h : Fall a m) :
    (r-m)=3 ∨ (m-b)%6=0 := by
  have := f.2.1.1
  by_cases n : r-m=3
  · exact .inl n
  exact .inr (mod_six f g k u h (by omega))

end Xinghan.Late

