import RowProbe

namespace Xinghan.Late
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate PrimeRows Finset Filter
open scoped Classical

variable {p q r m x y z a b t N B H : ℕ} {c θ C : ℝ}

/-- Connecting to any previously seen vertex, with a height budget. -/
def Arrived (p B m : ℕ) := ∃ x, Link B m x ∧ ¬Fresh p x
def Release (p H m : ℕ) := p < H ∧ ¬Arrived p (H-1) m ∧ Arrived p H m

theorem Arrived.mono (a : Arrived p B m) (l : B ≤ H) : Arrived p H m := by
  obtain ⟨z,t,n⟩ := a
  exact ⟨z,t.mono l,n⟩

theorem Arrived.along (a : Arrived p B m) (l : Link B x m) : Arrived p B x := by
  obtain ⟨z,t,n⟩ := a
  exact ⟨z,l.trans t,n⟩

theorem old_bound (h : ¬Fresh p x) (u : 2 < p) : x < p := by
  by_cases b : x ≤ 2
  · omega
  have t : Prior p (2*x) := Classical.byContradiction fun n => h ⟨by omega,n⟩
  obtain ⟨z,_,l⟩ := prior_iff.mp t
  omega

theorem no_signal (h : Trapped r m) : ¬Arrived (r+m) (r+m) m := by
  rintro ⟨x,t,n⟩
  exact n (h.2 _ t)

theorem first_signal (h : Trapped r m) (a : Arrived (r+m) B m) :
    ∃ H ≤ B, Release (r+m) H m := by
  have can : ∃ v, Arrived (r+m) v m := ⟨B,a⟩
  have t : r+m < Nat.find can :=
    lt_of_not_ge fun k => no_signal h ((Nat.find_spec can).mono k)
  exact ⟨_,Nat.find_min' can a,t,Nat.find_min can (by omega : Nat.find can-1 < Nat.find can),
    Nat.find_spec can⟩

/-- Sharp two-child witness for the first late release. -/
theorem release_iff (u : 2 < p) (b : m ≤ p) (t : p < H) (a : ¬Arrived p (H-1) m) :
    Arrived p H m ↔ ∃ x y, Fall H x ∧ Fall H y ∧ Link (H-1) m x ∧ Arrived p (H-1) y := by
  constructor
  · rintro ⟨z,j,n⟩
    have c : Touch H m := Classical.byContradiction fun i =>
      a ⟨z,fixed (by omega) j i,n⟩
    have d : Touch H z := Classical.byContradiction fun i =>
      a ⟨z,(fixed (by have := old_bound n u; omega) j.symm i).symm,n⟩
    obtain ⟨x,f,l⟩ := c
    obtain ⟨y,g,k⟩ := d
    exact ⟨x,y,f,g,l,⟨z,k.symm,n⟩⟩
  rintro ⟨x,y,f,g,l,d⟩
  exact (d.mono (show H-1 ≤ H by omega)).along
    (.down g le_rfl (.up f le_rfl (l.mono (by omega))))

theorem separate (u : Fall H x) (v : Fall H y)
    (a : ¬Arrived p (H-1) x) (b : Arrived p (H-1) y) :
    ¬∃ z, Drain x z ∧ Drain y z := by
  rintro ⟨z,t,l⟩
  have j := u.lt
  have k := v.lt
  exact a (b.along ((subpath (by omega : x ≤ H-1) t).trans
    (subpath (by omega : y ≤ H-1) l).symm))

theorem Release.clash (a : Release p H m) (u : 2 < p) (b : m ≤ p) : ¬JoinAt H := by
  obtain ⟨x,y,f,g,t,l⟩ := (release_iff u b a.1 a.2.1).mp a.2.2
  exact fun j => separate f g (fun z => a.2.1 (z.along t)) l (j _ _ f g)

theorem Release.unique (a : Release p H m) (b : Release p B m) : H=B := by
  rcases lt_trichotomy H B with h|h|h
  · exact (b.2.1 (a.2.2.mono (by omega))).elim
  · exact h
  exact (a.2.1 (b.2.2.mono (by omega))).elim

theorem reached_signal (a : PrimeReach m) (p : ℕ) : ∃ H, Arrived p H m := by
  obtain ⟨B,g⟩ := reach_iff.mp a
  exact ⟨B,0,(link_zero.mpr g).symm,fun s => (by have := s.1;omega)⟩

end Xinghan.Late

