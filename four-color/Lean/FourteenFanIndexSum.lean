import FourteenFanIndexCut

/-! 对边逐条满足同一个整数恒等式，任选标定及时间切口都可求和。 -/

namespace Xinghan.Joint.FanIndex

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

open PulseField (cA cB cC cD table quiet splitAt)
variable {B C : (V → Bool) → (V → Bool) → Prop} {X : Type} {s₀ : List X}
  {F H₀ : X → Int} {R : (V → Bool) → (V → Bool) → Int}

open PulseMass (count cell live)
open Xinghan.Fixed (turn)
open Xinghan.Shadow (back redo undo)

open PulseField (heavy)
open EqualEvents (forked)
open SoloClock (ab cd alternating)
open Xinghan.Ten (dial dial_one)
variable {i₃ i₄ j₁ j₂ : Time} {F P Q : Time → Int} {c₃ : Color}

open NearSplit (regular skips hits other)
open TenSlices (grid)

open HalfWindow (half hole frequency)

open TightSlots (tightAt)
open PulseField (turnSum)
open Area (add_faces)

open FanWinding (core hit across piece)
variable {L : V → Time}

def labels (G : Graph V) (A : Time → V → Color → Int) (N : Int) (x : V) (L : V → Time) :=
  ∀ y, G.edge x y → hole A N x y (L y)

theorem choose (a : table G Y N A) (r : core G A N x) :
    ∃ L, labels G A N x L := by
  obtain ⟨L,g,_⟩ := TightSlots.circle a r.1
  exact ⟨L,fun y e => g y (r.2 y e)⟩

theorem edge_law (a : table G Y N A) (r : alternating A N x) (u : labels G A N x L)
    (t : tri G x y z) (g : ab A N x i₀) :
    2 * value A N y z + 3 * FanField.gradient (offset L i₀) y z = 30 * flux L i₀ y z := by
  have b := t.1
  have c := G.symm t.2.2
  rcases TightSlots.adjacent a r b c t.2.1 (u _ b) (u _ c) with f|f
  · exact plus a r b c (u _ b) (u _ c) f g
  have j := plus a r c b (u _ c) (u _ b) f g
  unfold FanField.gradient flux value at j ⊢
  rw [integer_lift.skew (heavy A N y) (heavy A N z)]
  omega

theorem sum_law (a : table G Y N A) (r : alternating A N x) (u : labels G A N x L)
    (h : ∀ y z, (y,z) ∈ E → tri G x y z) (g : ab A N x i₀) :
    2 * total E (value A N) + 3 * total E (FanField.gradient (offset L i₀)) =
    30 * total E (flux L i₀) := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨y,z⟩ := e
    specialize ih fun w v m => h w v (List.mem_cons_of_mem _ m)
    have p := edge_law a r u (h y z List.mem_cons_self) g
    simp only [total_cons]
    omega

theorem time_index (a : table G Y N A) (h : Surface G.edge Y fs) (r : core G A N x)
    (u : labels G A N x L) (g : ab A N x i₀) :
    total (linkTable fs x) (flux L i₀) = FanWinding.index fs A N (fun w => w = x) := by
  have e := sum_law a r.1 u (E := linkTable fs x)
    (fun _ _ p => Shore.read_cyclic h (mem_table.mp p)) g
  rw [FanField.inside_sum h (FanWinding.inside a r.1),
      (relate A N x (fs := fs) h.1).1,FanWinding.reduction a h (FanWinding.one r),
      (FanWinding.law a h (FanWinding.one r)).1] at e
  omega

end Xinghan.Joint.FanIndex
