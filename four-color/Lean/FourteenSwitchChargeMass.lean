import FourteenFaceSwitchResult

/-! 手术只影响共边两侧。对任何区域，面和的变化量等于它在两侧的指示差乘以负四。 -/

namespace Xinghan.Joint.SwitchCharge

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
open Xinghan.Joint.FaceCuts
open Xinghan.Joint.PortField (inlet admissible)
variable {i₃ i₄ o : Seat}
open Xinghan.Joint.PortPairs
open Xinghan.Joint.SquareStep (label centered)
open Xinghan.Joint.Completion (tones)
open Xinghan.Joint.Directed (path)
open Xinghan.Joint.CommonEdge (compatible cutSide)
open Xinghan.Joint.FaceSwitch (avoids off_zero inner off fee over possible change)
open Xinghan.Joint.RouteCost (accepts trip atLeast)
variable {f : Face V} {p₁ : V → Int}

theorem unit_mass (m : sheet G v Y fs) (e : inner fs x y) (h : region fs A) :
    mass fs (row (unitEdge x y)) A = sign A x y := by
  have i := FaceSwitch.present m.shortest.1.1 e
  have k : x ≠ y := fun t => (cut G v).irr _ (t ▸ i)
  have a : [(x,y),(y,x)].Nodup := by simp [k]
  have b : [(x,y),(y,x)] ⊆ fs.flatMap sides := by simp [e.1,e.2]
  have n : ∀ w ∈ fs.flatMap sides, w ∉ [(x,y),(y,x)] →
      readOn A (unitEdge x y) w.1 w.2 = 0 := by
    rintro ⟨i,j⟩ _ z
    have u : avoids x y i j := by
      simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at z
      unfold avoids
      grind only
    simp [readOn,off_zero u]
  rw [sum_faces h _ (List.Subset.refl _),
    FaceParity.restrict_sum a (SmallControl.sides_once m.wheel m.shortest) b n]
  simp [total,readOn,unitEdge,unitOf,k,k.symm,sign,Int.sub_eq_add_neg]

theorem changed (t : FaceSwitch.adjust Y fs W U x y) (i : ts ⊆ fs) (A : V → V → Prop) :
    mass ts (row U) A = mass ts (row W) A - 4 * mass ts (row (unitEdge x y)) A := by
  induction ts with
  | nil => rfl
  | cons f ts ih =>
    have h := ih (fun _ l => i (List.mem_cons_of_mem _ l))
    rw [mass_cons,mass_cons,mass_cons,t.2 _ (i List.mem_cons_self),h]
    grind only

theorem formula (m : sheet G v Y fs) (e : inner fs x y)
    (t : FaceSwitch.adjust Y fs W U x y) (h : region fs A) :
    mass fs (row U) A = mass fs (row W) A - 4 * sign A x y := by
  rw [changed t (List.Subset.refl _),unit_mass m e h]

end Xinghan.Joint.SwitchCharge
