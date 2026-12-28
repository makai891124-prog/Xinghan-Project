import FourteenColorPatchResult

/-! 每对颜色的路径都在同一份实现中出现。路径起点取自同一张三角面。 -/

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

def corner (x y z u : V) := u = x ∨ u = y ∨ u = z

def touches (G : Graph V) (Y Z : Seat → V) (f : V → Color) (x y z : V) :=
  ∀ u, corner x y z u → ∀ α β, α ≠ β → Two f α β u → pinned G Y Z f α β u

theorem inside (n : Supports G l) (e : tri G x y z) (c : corner x y z u) : u ∈ l := by
  rcases c with rfl|rfl|rfl
  · exact (n.2 _ _ e.1).1
  · exact (n.2 _ _ e.1).2
  exact (n.2 _ _ e.2.1).2

theorem reach (n : Supports G l) (e : tri G x y z)
    (h : frame3 (grid G l Y Z ρ) N x y z i) (b : sample G l Y Z ρ i p q) :
    touches G (frame Y i) (frame Z i) (pair p q) x y z := by
  intro u c α β d a
  apply Classical.byContradiction
  intro k
  obtain ⟨r,t,m,g,f,_⟩ := ColorPatch.alter n (inside n e c) b a d k
  have j := DiamondRead.two_colors e h b m g
  apply f
  rcases c with rfl|rfl|rfl
  · exact j.1
  · exact j.2.1
  exact j.2.2

theorem choose (h : pattern f x y z) (d : α ≠ β) : ∃ u, corner x y z u ∧ Two f α β u := by
  have k : α = cA ∨ α = cC ∨ α = cD ∨ β = cA ∨ β = cC ∨ β = cD := by
    have t := PulseField.colors α
    have u := PulseField.colors β
    grind only
  have g : Two f α β x ∨ Two f α β y ∨ Two f α β z := by
    unfold pattern at h
    unfold Two
    grind only
  rcases g with g|g|g
  · exact ⟨x,.inl rfl,g⟩
  · exact ⟨y,.inr (.inl rfl),g⟩
  exact ⟨z,.inr (.inr rfl),g⟩

theorem six (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (e : tri (cut G v) x y z)
    (h : frame3 (grid (cut G v) l Y Z ρ) N x y z i) (b : sample (cut G v) l Y Z ρ i p q) :
    ∀ α β, α ≠ β → ∃ u, corner x y z u ∧ Two (pair p q) α β u ∧
      anchored (cut G v) (frame Y i) (frame Z i) (pair p q) α β u := by
  intro α β t
  obtain ⟨u,c,g⟩ := choose (DiamondRead.together e b h) t
  exact ⟨u,c,g,ColorPatch.upgrade (TenSlices.view w i) d (TenSlices.fringeAt a i)
    b.2.2.1 t (reach n e h b _ c _ _ t g)⟩

end Xinghan.Joint.SixRoots
