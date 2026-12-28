import FourteenFaceCutsRegion

/-! 余量是区域上的有限可加量。整盘余量为零时，两块互补区域恰好取相反的值。 -/

namespace Xinghan.Joint.FaceCuts

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
open Xinghan.Joint.StripFlow (sheet)
open Xinghan.Joint.OddFlow (insideList)
open Xinghan.Joint.BinaryRows (row row_at)
open Xinghan.Joint.Relative (one)
open Xinghan.Joint.Repaint (first second)
open Xinghan.Joint.OneSeat (single)
variable {g : V → Color} {μ h : V → Bool} {p : V → Int}
  {α β γ δ : Int} {i₁ i₂ : Seat}
open Xinghan.Joint.SquareStep (small double narrow feeds)
variable {A B : V → V → Prop} {F : (V → V → Prop) → Prop}
  {b₁ b₂ : (V → V → Prop) → Int}
open Xinghan.Joint.UnitCuts
variable {Q : Face V → Int} {f : Face V} {P : V → V → Int}

theorem all_hit (x y : V) : hit allSides x y = 1 := by simp [hit,allSides]

theorem mass_other (fs : List (Face V)) (Q : Face V → Int) (A : V → V → Prop) :
    mass fs Q (other A) = mass fs Q allSides - mass fs Q A := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [mass_cons,all_hit,hit_other]
    grind only

theorem rim_other (D : List (Edge V)) (P : V → V → Int) (A : V → V → Prop) :
    total D (readOn (other A) P) = total D (readOn allSides P) - total D (readOn A P) := by
  induction D with
  | nil => rfl
  | cons e D ih =>
    obtain ⟨x,y⟩ := e
    simp only [total_cons]
    unfold readOn at *
    rw [hit_other,all_hit]
    grind only

theorem additivity (t : request Y fs P Q allSides = 0) :
    regular (region fs) (request Y fs P Q) := by
  constructor
  · intro A B _ _
    have h := mass_add fs Q A B
    have u := rim_add (border Y) P A B
    unfold request
    omega
  intro A _
  unfold request at *
  rw [mass_other,rim_other]
  omega

def attainable (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V))
    (P : V → V → Int) (Q : Face V → Int) :=
  request Y fs P Q allSides = 0 ∧ fits (region fs) D (request Y fs P Q)

theorem absolute (t : attainable Y fs D P Q) (a : region fs A) :
    -capacity D A ≤ request Y fs P Q A ∧ request Y fs P Q A ≤ capacity D A := by
  refine ⟨?_,t.2 _ a⟩
  have e := t.2 _ ((family fs).flip _ a)
  have k : toll (other A) = toll A := by
    funext x y
    unfold toll other
    grind only
  rw [(additivity t.1).rev _ a] at e
  unfold capacity at *
  rw [k] at e
  omega

end Xinghan.Joint.FaceCuts
