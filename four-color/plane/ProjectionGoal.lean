import AllTables

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Shadow (Seat Ink)
open Shadow.Seat
variable {S : Finset V} {x : V}
open Shadow (Word atSeat)
variable {w : Word} {A : Reduction.Graph V} {y : Seat → V} {f : V → Boundary.Color}

/-- It is enough to break complete coverage by connected, opposite-colour
    readings. The full one-quarter estimate is not required. -/
def ProjectionGoal : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V), Drawn R →
    ∀ z : DoorData R S, (∀ x ∈ degreeFive R S, RingData R (friends R S x)) →
    ∃ x ∈ degreeFive R S, ∃ (y : Seat → V) (U : Tables V),
      Fixed.Wheel (asGraph z.simple) x y ∧ StableAt (asGraph z.simple) x U ∧
      fiveTotals y U (oddReading (asGraph z.simple) x) < 2 * U.card

theorem projection_suffices (solution : ProjectionGoal) : SignGoal := by
  intro D _ _ G hp h
  apply (signs_iff hp.planar h).mpr
  by_contra bad
  let _ : Fintype (Lands G) := Fintype.ofFinite _
  obtain ⟨R,S,z⟩ := names_failure hp h.plain bad
  obtain ⟨x,_,y,U,w,closed,small⟩ := solution R S z.drawn (recorded_data z)
    (fun _ hx => local_ring z hx)
  exact (ne_of_lt small) (equal_odd_if_blocked w closed (critical_graph z).bad).symm

theorem projection_goal_iff : ProjectionGoal ↔ SignGoal := by
  refine ⟨projection_suffices,?_⟩
  intro sol V ft R S hp h ring
  have pos : 0 < (degreeFive R S).card := lt_of_lt_of_le
    (Nat.add_pos_left (by decide : 0 < 12) _) h.many
  obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
  obtain ⟨y,k⟩ := wheel_at h.simple hp h.names (ring x hx)
  have e := whole_stable (asGraph h.simple) x
  have a := solution_counts k (palette_iff.mp (colours_of_signs sol h.simple hp))
  have n := mt (sealed_iff k e).mpr (ne_of_gt a)
  have m := partition_readings k e
  refine ⟨x,hx,y,_,k,e,?_⟩
  omega

theorem real_plane_of_projections (solution : ProjectionGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (projection_suffices solution)

end Xinghan.Plane
