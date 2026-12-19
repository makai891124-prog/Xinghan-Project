import LateSignal

namespace Xinghan.Late
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate PrimeRows Finset Filter
open scoped Classical

variable {p q r m x y z a b t N B H : ℕ} {c θ C : ℝ}

def Permanent : Prop := ∃ r m, Trapped r m ∧ ∀ H, ¬Release (r+m) H m

theorem forever_iff (h : Trapped r m) :
    (∀ H, ¬Release (r+m) H m) ↔ ∀ H, ¬Arrived (r+m) H m := by
  constructor
  · intro a H v
    obtain ⟨t,_,k⟩ := first_signal h v
    exact a t k
  exact fun a H v => a H v.2.2

theorem travel (u : Link B x y) (d : PrimeReach y) : PrimeReach x := by
  obtain ⟨N,k⟩ := reach_iff.mp d
  exact ((u.symm.mono (le_max_left B N)).carry (k.mono (le_max_right _ _))).ambient

/-- Releases may happen arbitrarily late. The decreasing parameter is
the old prime rank, never the height at which it is actually reached. -/
theorem complete_incident (a : ¬Permanent) (h : Incident x y) : PrimeReach x := by
  suffices ∀ n u v, u+v=n → Incident u v → PrimeReach u from this _ _ _ rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v e i
    rcases contract i with g|⟨s,t,w,k,j⟩
    · exact g.ambient
    have l : ∃ H, Release (s+t) H t :=
      Classical.byContradiction fun b => a ⟨s,t,w,not_exists.mp b⟩
    obtain ⟨H,_,_,z,g,b⟩ := l
    apply travel j
    apply travel g
    by_cases c : z ≤ 2
    · exact .root _ c
    have d : Prior (s+t) (2*z) :=
      Classical.byContradiction fun f => b ⟨by omega,f⟩
    obtain ⟨y,m,h⟩ := prior_iff.mp d
    exact ih (z+y) (by omega) z y rfl m

theorem reached_iff :
    (∀ z, PrimeReach z) ↔ ¬Isolated ∧ ¬Permanent := by
  constructor
  · intro h
    refine ⟨(covered.mp h).1,?_⟩
    rintro ⟨r,m,t,n⟩
    obtain ⟨H,b⟩ := reached_signal (h m) (r+m)
    exact (forever_iff t).mp n H b
  rintro ⟨i,a⟩
  apply covered.mpr
  refine ⟨i,?_⟩
  rintro ⟨r,m,t,n⟩
  exact n (complete_incident a (show Incident m r from .inr t.1.1.2.1))

theorem exact_bridge :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔
      (DoubleFailure ∨ SingleFailure → Isolated ∨ Permanent) := by
  rw [every_split,rigidity_iff_reach,reached_iff]
  have d : Permanent → DoubleFailure := by
    rintro ⟨r,m,h,_⟩
    exact ⟨r,m,h.1⟩
  tauto

/-- Descending to the terminal and then meeting an older row is enough.
No uniform bound on the first time is required. -/
theorem late_failure (t : Trapped r m) (a : PrimeReach m) :
    ∃ H, Release (r+m) H m ∧ ¬JoinAt H := by
  obtain ⟨B,w⟩ := reached_signal a (r+m)
  obtain ⟨H,_,k⟩ := first_signal t w
  exact ⟨H,k,k.clash (by have := t.1.1.1;omega) (by omega)⟩

end Xinghan.Late

