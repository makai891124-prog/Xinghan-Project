import ShortConnection

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Kempe (Link Two Adj Noncrossing switchAt)
variable {a b c d j : V} {m n u v w : Hue} {F : Tables V} {f : V → Hue}
variable {i x : V} {A : Reduction.Graph V}
open Shadow (Seat)
open Shadow.Seat
variable {y : Seat → V} {S : Finset V}

theorem bounded_wheel [Fintype V] (k : Fixed.Wheel A x y) (p : Fixed.Good A x f) :
    let R := (Reduction.cut A x).edge
    ∃ g, MovesAt R (y q) (y r) (y s) (y t) f (6 * Fintype.card V + 3) g ∧
      Kempe.Proper R g ∧ g (y r) = f (y r) ∧ g (y s) = f (y s) ∧ hasPair R (y q) (y t) g :=
  short_connection (wheel_arc k) (fun ⦃_ _⦄ e => p _ _ e)

/-- Any one end-family violating the compulsory counts suffices. -/
theorem wheel_exception (k : Fixed.Wheel A x y)
    (z : EndFamily (Reduction.cut A x).edge (y q) (y r) (y s) (y t) m n F)
    (h : ¬10 ∣ F.card ∨ 5 * (reachBins (Reduction.cut A x).edge F (y q) (y t)).card ≠
      3 * F.card) : Boundary.Colorable A.edge := by
  by_contra bad
  obtain ⟨i,w,e⟩ := ten_or_zero (full_at_wheel k bad) z
  exact h.elim (fun d => d ⟨i,w⟩) (fun d => d (by omega))

def CountBreak (A : Reduction.Graph V) (x : V) (y : Seat → V) :=
  ∃ m n F, EndFamily (Reduction.cut A x).edge (y q) (y r) (y s) (y t) m n F ∧
    (¬10 ∣ F.card ∨ 5 * (reachBins (Reduction.cut A x).edge F (y q) (y t)).card ≠ 3 * F.card)

def FractionGoal : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V) (h : Restricted R S),
    ∃ x ∈ degreeFive R S, ∃ y, Fixed.Wheel (asGraph h.simple) x y ∧
      CountBreak (asGraph h.simple) x y

theorem signs_of_fractions (solution : FractionGoal) : SignGoal := by
  intro D _ _ G hp h
  apply (signs_iff hp.planar h).mpr
  by_contra bad
  let _ : Fintype (Lands G) := Fintype.ofFinite _
  obtain ⟨R,S,z⟩ := names_failure hp h.plain bad
  obtain ⟨x,_,y,k,m,n,F,t,u⟩ := solution R S (first_restrictions z)
  exact (critical_graph z).bad (wheel_exception k t u)

theorem real_plane_of_fractions (solution : FractionGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (signs_of_fractions solution)

end Xinghan.Plane
