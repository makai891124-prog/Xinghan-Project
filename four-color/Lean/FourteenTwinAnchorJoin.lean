import FourteenTwinAnchorMotion

/-! 在同一份实现中，两个零区不仅都能抵达五圈，而且抵达同一个 A 根。 -/

namespace Xinghan.Joint.TwinAnchor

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

open TwinField (patch)
open PhaseMass (move)
open HalfWindow (hole)

theorem one_more (b : patch G p false x u) (e : G.edge x y) (t : p y = false) :
    patch G p false y u :=
  reverse_walk ((reverse_walk b).step (.inl e) t)

theorem at_two (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (b : sample (cut G v) l Y Z ρ i p q) (j : x ∈ l)
    (r : alternating (grid (cut G v) l Y Z ρ) N x) (c : p x = false) :
    patch (cut G v) p false x (frame Y i .r) := by
  rcases (FourBeat.zeros n w d a b j r).1 c with t|t
  · exact t
  have g : p (frame Y i .r) = false := congrFun b.2.2.1.left .r
  exact t.step (.inr (TenSlices.fringeAt a i .r).1) g

theorem at_zero (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (b : sample (cut G v) l Y Z ρ i p q) (j : x ∈ l)
    (r : alternating (grid (cut G v) l Y Z ρ) N x) (c : q x = false) :
    patch (cut G v) q false x (frame Y i .p) := by
  rcases (FourBeat.zeros n w d a b j r).2 c with t|t
  · exact t
  have g : q (frame Y i .p) = false := congrFun b.2.2.1.right .p
  exact t.step (.inl (TenSlices.fringeAt a i .t).1) g

def meeting (G : Graph V) (p q : V → Bool) (y z u : V) :=
  patch G p false y u ∧ patch G q false z u

theorem joined (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (b : sample (cut G v) l Y Z ρ (i+1) p q)
    (h : window (cut G v) l Y Z ρ N x y z i) :
    (pair p q x = cC ∧ meeting (cut G v) p q y z (frame Y (i+1) .r)) ∨
    (pair p q x = cD ∧ meeting (cut G v) p q y z (frame Y (i+1) .p)) := by
  have j := (n.2 _ _ h.face.1).1
  rcases DiamondRead.together h.face b h.mid with ⟨m,k,g⟩|⟨m,k,g⟩
  · have u := at_two n w d a b j h.alt (congrArg Prod.fst m)
    have t := first_link n w d a b h k
    exact .inl ⟨m,one_more u h.face.1 (congrArg Prod.fst k),
      one_more t h.face.2.1 (congrArg Prod.snd g)⟩
  have u := at_zero n w d a b j h.alt (congrArg Prod.snd m)
  have t := second_link n w d a b h g
  exact .inr ⟨m,one_more t ((cut G v).symm h.face.2.1) (congrArg Prod.fst k),
    one_more u ((cut G v).symm h.face.2.2) (congrArg Prod.snd g)⟩

end Xinghan.Joint.TwinAnchor
