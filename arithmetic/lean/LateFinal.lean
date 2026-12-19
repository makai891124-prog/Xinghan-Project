import LateTies
import LateCount

namespace Xinghan.Late
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate PrimeRows Finset Filter
open scoped Classical

variable {p q r m x y z a b t N B H : ℕ} {c θ C : ℝ}

theorem waiting_iff : Waiting p x ↔ ¬Arrived p x x := by
  constructor
  · rintro ⟨q,l,H,b,v⟩ ⟨z,a,n⟩
    apply v
    refine ⟨z,a.mono b,fun u => n ⟨u.1,fun w => u.2 ?_⟩⟩
    obtain ⟨y,e,t⟩ := prior_iff.mp w
    exact prior_iff.mpr ⟨y,e,t.trans_le l⟩
  exact fun b => ⟨p,le_rfl,x,le_rfl,b⟩

/-- A single parent outside the hereditary rare set is enough for
an opening, without any bound on its height. -/
theorem one_parent (u : 0 < c) (h : SeedCut c (r+m))
    (f : First r m) (v : Fall x m) (z : ¬Closed c x) :
    ∃ H ≤ x, OpenAt r m H := by
  apply first_open f
  exact Classical.byContradiction fun n =>
    z (whole u h v.lt.le n (.up v le_rfl .stop))

theorem low_parent (u : 0 < c) (h : SeedCut c (r+m)) (f : First r m)
    (v : Fall x m) (z : ¬shortage c x) : ∃ H ≤ x, OpenAt r m H :=
  one_parent u h f v (fun a => z a.self.2)

theorem forever_low (u : 0 < c) (h : SeedCut c (r+m)) (f : First r m)
    (n : ∀ H, ¬OpenAt r m H) (v : Link B m x) : Closed c x := by
  have s : ¬Arrived (r+m) (B+m) m := by
    intro g
    obtain ⟨H,_,a⟩ := first_open f g
    exact n _ a
  exact whole u h (by omega) s (v.mono (by omega))

theorem frozen :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔
      ((∃ r m, First r m) → Isolated ∨ ∃ r m, First r m ∧ ∀ H, ¬OpenAt r m H) := by
  have ex : BinaryGoldbach ↔ ¬Isolated ∧ ¬∃ r m, First r m := by
    rw [every_split]
    have d : (∃ r m, First r m) ↔ DoubleFailure ∨ SingleFailure := by
      constructor
      · rintro ⟨r,m,f⟩
        by_cases a : Prior (r+m) (2*r)
        · exact .inr ⟨r,m,f,a⟩
        exact .inl ⟨r,m,f,a⟩
      rintro (⟨r,m,h⟩|⟨r,m,h⟩)
      · exact ⟨r,m,h.1⟩
      exact ⟨r,m,h.1⟩
    rw [d]
    tauto
  rw [ex,rigidity_iff_reach,local_total]
  constructor
  · intro g e
    by_contra! n
    exact (g.mpr n).2 e
  intro w
  constructor
  · rintro ⟨i,a⟩
    exact ⟨i,fun r m f => (a ⟨r,m,f⟩).elim⟩
  rintro ⟨i,h⟩
  refine ⟨i,fun e => ?_⟩
  obtain ⟨r,m,g,f⟩ := (w e).resolve_left i
  obtain ⟨H,u⟩ := h r m g
  exact f H u

/-- Passing the modular tests at a genuine prime pattern does not
certify that the lower vertices are terminals. -/
theorem arithmetic_example :
    Ray 23 18 ∧ Ray 29 12 ∧ Ray 29 18 ∧ ¬Ray 23 12 ∧ Split 18 ∧ Split 12 := by
  refine ⟨?_,?_,?_,?_,⟨31,5,?_,?_,?_,?_⟩,⟨19,5,?_,?_,?_,?_⟩⟩ <;>
    norm_num [Ray]

end Xinghan.Late

#print axioms Xinghan.Late.Closed.self
#print axioms Xinghan.Late.Closed.child
#print axioms Xinghan.Late.seed_route
#print axioms Xinghan.Late.open_route
#print axioms Xinghan.Late.count_gap
#print axioms Xinghan.Late.finite_seeds
#print axioms Xinghan.Late.Arrived.mono
#print axioms Xinghan.Late.Arrived.along
#print axioms Xinghan.Late.old_bound
#print axioms Xinghan.Late.no_signal
#print axioms Xinghan.Late.first_signal
#print axioms Xinghan.Late.release_iff
#print axioms Xinghan.Late.separate
#print axioms Xinghan.Late.Release.clash
#print axioms Xinghan.Late.Release.unique
#print axioms Xinghan.Late.reached_signal
#print axioms Xinghan.Late.forever_iff
#print axioms Xinghan.Late.travel
#print axioms Xinghan.Late.complete_incident
#print axioms Xinghan.Late.reached_iff
#print axioms Xinghan.Late.exact_bridge
#print axioms Xinghan.Late.late_failure
#print axioms Xinghan.Late.SeedCut.mono
#print axioms Xinghan.Late.seed_cut
#print axioms Xinghan.Late.SeedAt.older
#print axioms Xinghan.Late.waiting
#print axioms Xinghan.Late.whole
#print axioms Xinghan.Late.retained
#print axioms Xinghan.Late.wait_count
#print axioms Xinghan.Late.uniform
#print axioms Xinghan.Late.parent_union
#print axioms Xinghan.Late.alone_before
#print axioms Xinghan.Late.start_bound
#print axioms Xinghan.Late.first_open
#print axioms Xinghan.Late.OpenAt.unique
#print axioms Xinghan.Late.lower_witness
#print axioms Xinghan.Late.OpenAt.witness
#print axioms Xinghan.Late.opening
#print axioms Xinghan.Late.OpenAt.clash
#print axioms Xinghan.Late.immediate
#print axioms Xinghan.Late.direct_iff
#print axioms Xinghan.Late.local_total
#print axioms Xinghan.Late.rooted
#print axioms Xinghan.Late.ranked
#print axioms Xinghan.Late.Prior_descent
#print axioms Xinghan.Late.rank_iff
#print axioms Xinghan.Late.event_of_lower
#print axioms Xinghan.Late.conflict_of_death
#print axioms Xinghan.Late.no_tie
#print axioms Xinghan.Late.prefix_exact
#print axioms Xinghan.Late.direct_tie
#print axioms Xinghan.Late.no_reflection
#print axioms Xinghan.Late.three_progression
#print axioms Xinghan.Late.mod_six
#print axioms Xinghan.Late.direct_link
#print axioms Xinghan.Late.tie_gap
#print axioms Xinghan.Late.count_fights
#print axioms Xinghan.Late.many_fights
#print axioms Xinghan.Late.quiet
#print axioms Xinghan.Late.tied_peak
#print axioms Xinghan.Late.aggregate
#print axioms Xinghan.Late.waiting_iff
#print axioms Xinghan.Late.one_parent
#print axioms Xinghan.Late.low_parent
#print axioms Xinghan.Late.forever_low
#print axioms Xinghan.Late.frozen
#print axioms Xinghan.Late.arithmetic_example

