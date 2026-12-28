import FourteenSixRootsAll

/-! 两对颜色不能停在边界第三点。将其余四种可能的终点压缩到一个或两个席位。 -/

namespace Xinghan.Joint.SixRoots

open Classical
open Xinghan.Reduction
open Xinghan.Shadow (Seat)
open Xinghan.Boundary (Color)
open Xinghan.Ten (Time Face)
open Xinghan.Kempe (Walk Two Link paint paint_in paint_out flip swap_proper component_closed)
open Xinghan.Fixed (Wheel switchCube)
open PulseField (cA cB cC cD table)
open RimPhase (state fringe phase)
open TenSlices (frame grid signs)
open SharedTruth (sample)
open IndependentFields (member)
open Chambers (tri)
open SoloClock (ab cd alternating)
open JointSlots (frame3)
open DiamondRead (pair pattern restricted same3)

variable {V : Type} {G : Graph V} {x y z u w v a b c : V} {l s : List V}
  {p q r t : V → Bool} {Y Z : Seat → V} {ρ τ : Seat → Bool} {i j : Time}
  {α β γ : Color} {f g : V → Color} {N : Int} {fs : List (Face V)}

open ColorPatch (port pinned anchored rim)

def connects (G : Graph V) (Y : Seat → V) (f : V → Color) (x y z : V) (α β : Color) :=
  ∃ u, corner x y z u ∧ rim G Y f α β u

theorem two (n : Supports G l) (a : fringe G Y Z) (e : tri G x y z)
    (h : frame3 (grid G l Y Z ρ) N x y z i) (b : sample G l Y Z ρ i p q) :
    connects G (frame Y i) (pair p q) x y z cA cC ∧
      connects G (frame Y i) (pair p q) x y z cA cD := by
  have t := DiamondRead.together e b h
  have r := reach n e h b
  have u := DiamondRead.bounds
  obtain ⟨v,k,j⟩ := choose t u.1
  obtain ⟨w,m,g⟩ := choose t u.2.1
  exact ⟨⟨v,k,ColorPatch.avoid (TenSlices.fringeAt a i) b.2.2.1 u.1 (r v k _ _ u.1 j)
      (fun o => (ColorPatch.ports o).1)⟩,
    ⟨w,m,ColorPatch.avoid (TenSlices.fringeAt a i) b.2.2.1 u.2.1 (r w m _ _ u.2.1 g)
      (fun o => (ColorPatch.ports o).2.1)⟩⟩

theorem direct (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (e : tri (cut G v) x y z)
    (h : frame3 (grid (cut G v) l Y Z ρ) N x y z i) (b : sample (cut G v) l Y Z ρ i p q)
    (m : ∀ j, port α β j → ∃ k, (cut G v).edge (frame Z i j) (frame Z i k) ∧ ¬port α β k)
    (r : α ≠ β) : connects (cut G v) (frame Y i) (pair p q) x y z α β := by
  obtain ⟨u,k,_,l⟩ := six n w d a e h b _ _ r
  exact ⟨u,k,ColorPatch.direct l m⟩

end Xinghan.Joint.SixRoots
