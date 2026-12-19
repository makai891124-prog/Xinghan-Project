import RowRelease

namespace Xinghan.PrimeRows
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate Finset
open scoped Classical

variable {p q r m x y a b t N : ℕ}

def Isolated := ∃ m, Alone m
def Stalled := ∃ r m, Trapped r m ∧ ¬PrimeReach m
def DoubleFailure := ∃ r m, Birth r m
def SingleFailure := ∃ r m, Immediate r m

theorem covered :
    (∀ z, PrimeReach z) ↔ ¬Isolated ∧ ¬Stalled := by
  constructor
  · refine fun h => ⟨?_,?_⟩
    · rintro ⟨m,k⟩
      exact isolated k (h m)
    rintro ⟨r,m,_,k⟩
    exact k (h m)
  rintro ⟨i,s⟩ x
  by_cases l : x ≤ 2
  · exact .root _ l
  have u : 2 < x := by omega
  have can : ∃ y, Incident x y := by
    by_cases a : Split x
    · obtain ⟨y,e⟩ := (split_iff u).mp a
      exact ⟨y,.inl ((ray_iff u).mpr e)⟩
    have d : Diff x := Classical.byContradiction fun n => i ⟨x,⟨u,a⟩,n⟩
    obtain ⟨q,e⟩ := (actual_diff u).mp d
    have := e.1
    exact ⟨x+q,.inr ((ray_iff (by omega : 2 < x+q)).mpr (shift_edge e))⟩
  obtain ⟨y,k⟩ := can
  rcases contract k with t|⟨a,b,h,_,g⟩
  · exact t.ambient
  have v : PrimeReach b := Classical.byContradiction fun n => s ⟨a,b,h,n⟩
  obtain ⟨D,c⟩ := reach_iff.mp v
  exact ((g.symm.mono (le_max_left _ D)).carry (c.mono (le_max_right _ _))).ambient

theorem every_split :
    BinaryGoldbach ↔ ¬Isolated ∧ ¬DoubleFailure ∧ ¬SingleFailure := by
  rw [no_roots]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · rintro ⟨m,k⟩
      exact h m k.1
    · rintro ⟨r,m,k⟩
      exact h m k.1.root
    rintro ⟨r,m,k⟩
    exact h m k.1.root
  rintro ⟨i,b,f⟩ m h
  rcases root_options h with k|⟨r,k|k⟩
  · exact i ⟨m,k⟩
  · exact b ⟨r,m,k⟩
  exact f ⟨r,m,k⟩

theorem reduced :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔
      (DoubleFailure ∨ SingleFailure → Isolated ∨ Stalled) := by
  rw [every_split,rigidity_iff_reach,covered]
  have d : Stalled → DoubleFailure := by
    rintro ⟨r,m,h,_⟩
    exact ⟨r,m,h.1⟩
  tauto

theorem no_hidden (h : ¬DoubleFailure) :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔ (SingleFailure → Isolated) := by
  have n : ¬Stalled := by
    rintro ⟨r,m,k,_⟩
    exact h ⟨r,m,k.1⟩
  rw [reduced]
  tauto

theorem direct_release (g : Link (r+m) m x) (f : Ray x y)
    (d : x+y < r+m) : ¬Trapped r m :=
  fun k => d.not_ge (k.nochild g f)

/-- Any two consecutive first edges in the signed filtration with
different ranks have disjoint trapped components, even at different caps. -/
theorem same_rank (h : Trapped r m) (l : Link (r+m) m x)
    (t : Trapped a b) (v : Link (a+b) b x) : r+m=a+b := by
  apply le_antisymm
  · by_contra! d
    have w := l.trans (v.symm.mono d.le)
    have := h.noparent w t.1.1.2.1
    omega
  by_contra! d
  have w := v.trans (l.symm.mono d.le)
  have := t.noparent w h.1.1.2.1
  omega

end Xinghan.PrimeRows

