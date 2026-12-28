import FourteenUnitCutsResult

/-! 区域是整张整张选取的三角面。一次选取在同一面的三个有向边位上给出同一回答。 -/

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

def region (fs : List (Face V)) (A : V → V → Prop) :=
  ∀ x y z, CyclicFace fs x y z → (A x y ↔ A y z)

theorem family (fs : List (Face V)) : domain (region fs) := by
  constructor
  · intro A B a b x y z f
    exact and_congr (a _ _ _ f) (b _ _ _ f)
  · intro A B a b x y z f
    exact or_congr (a _ _ _ f) (b _ _ _ f)
  intro A a x y z f
  exact not_congr (a _ _ _ f)

def allSides (_ _ : V) := True

theorem all_region (fs : List (Face V)) : region fs allSides :=
  fun _ _ _ _ => Iff.rfl

noncomputable def mass (fs : List (Face V)) (Q : Face V → Int) (A : V → V → Prop) :=
  (fs.map fun f => hit A f.1 f.2.1 * Q f).sum

noncomputable def readOn (A : V → V → Prop) (W : V → V → Int) (x y : V) :=
  hit A x y * W x y

noncomputable def request (Y : Seat → V) (fs : List (Face V)) (P : V → V → Int)
    (Q : Face V → Int) (A : V → V → Prop) :=
  mass fs Q A - total (border Y) (readOn A P)

theorem mass_cons (fs : List (Face V)) (f : Face V) (Q : Face V → Int)
    (A : V → V → Prop) :
    mass (f::fs) Q A = hit A f.1 f.2.1 * Q f + mass fs Q A := rfl

theorem mass_add (fs : List (Face V)) (Q : Face V → Int) (A B : V → V → Prop) :
    mass fs Q (meet A B) + mass fs Q (join A B) = mass fs Q A + mass fs Q B := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have t := hit_add A B f.1 f.2.1
    simp only [mass_cons]
    grind only

theorem rim_add (D : List (Edge V)) (P : V → V → Int) (A B : V → V → Prop) :
    total D (readOn (meet A B) P) + total D (readOn (join A B) P) =
    total D (readOn A P) + total D (readOn B P) := by
  induction D with
  | nil => rfl
  | cons e D ih =>
    obtain ⟨x,y⟩ := e
    have t := hit_add A B x y
    simp only [total_cons]
    unfold readOn at *
    grind only

end Xinghan.Joint.FaceCuts
