import FourteenPulseFieldLocate

/-! 多数时刻集可以为空。环绕权仍在负三至正三之间，仍保留模五高度差，所以每张面只能给零或正负五。 -/

namespace Xinghan.Joint.PulseField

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

open Xinghan.Fixed (Wheel pos)
open Xinghan.Shadow (atSeat next)
open Xinghan.Ten (Time Stamp outer recent Sparse Pair Triangle winding integer_lift)
open Xinghan.Flux (surface_iff)
open SquareTurn (compatible)
open Chambers (tri)
open TwinField (patch)
open TwinNumbers (beyond)
open OuterKernel (trace)
open RimPhase (state fringe phase roll tick track rooted)
open PhaseSteps (code wheel onward five_tick)
open SignedSum (acc mark change exchange marked)
open PhaseMass (mass)
open Xinghan.Fixed (switchCube cube_nodup)
variable {p q r t : V → Bool} {Z : Seat → V} {ρ τ : Seat → Bool}
  {i₁ i₂ : Seat} {i₀ j₀ : Time} {c₁ c₂ : Color} {N : Int}
  {A : Time → V → Color → Int} {f : Face V}

theorem increments (P Q : Stamp) :
    -3 ≤ winding P Q ∧ winding P Q ≤ 3 ∧
    (winding P Q - (Ten.height Q - Ten.height P)) % 5 = 0 := by
  unfold winding TenLocal.weight TenLocal.norm
  split
  · omega
  split <;> omega

theorem charge (A : Time → V → Color → Int) (N : Int) (x y z : V) :
    turnSum A N x y z = 5 ∨ turnSum A N x y z = -5 ∨ turnSum A N x y z = 0 := by
  have t (u v : V) := increments (heavy A N u) (heavy A N v)
  have a := t x y
  have b := t y z
  have c := t z x
  unfold turnSum
  omega

theorem regroup (A : Time → V → Color → Int) (N : Int) (fs : List (Face V)) :
    Area.add_faces fs (turnSum A N) =
      total (fs.flatMap sides) (fun u v => winding (heavy A N u) (heavy A N v)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨x,y,z⟩
    simp only [Area.add_faces,total,sides,List.flatMap_cons,List.cons_append,List.nil_append,
      List.map_cons,List.sum_cons,turnSum] at ih ⊢
    omega

theorem integral (a : table G Y N A) (s : Surface G.edge Y fs) :
    Area.add_faces fs (turnSum A N) = 10 := by
  rw [regroup,Surgery.side_sum s (fun _ _ => integer_lift.skew _ _)]
  exact integer_lift.outer_ten (heavy A N) (rim a)

noncomputable def peaks (fs : List (Face V)) (A : Time → V → Color → Int) (N k : Int) :=
  MirrorFace.mass fs (fun x y z => turnSum A N x y z = k)

theorem add (fs : List (Face V)) (A : Time → V → Color → Int) (N : Int) :
    Area.add_faces fs (turnSum A N) = 5 * (peaks fs A N 5 - peaks fs A N (-5)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨x,y,z⟩
    simp only [peaks,MirrorFace.mass,Area.add_faces,List.map_cons,List.sum_cons] at ih ⊢
    rcases charge A N x y z with e|e|e <;> simp [mark,e] at ih ⊢ <;> omega

theorem two (a : table G Y N A) (s : Surface G.edge Y fs) :
    peaks fs A N 5 = 2 + peaks fs A N (-5) := by
  have z := add fs A N
  rw [integral a s] at z
  omega

end Xinghan.Joint.PulseField
