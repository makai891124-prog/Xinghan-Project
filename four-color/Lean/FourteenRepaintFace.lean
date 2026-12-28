import FourteenRepaintBit

/-! 选中一对簇后，恰好将它们共同接触的三角面逐张反号。 -/

namespace Xinghan.Joint.Repaint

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
open Xinghan.Joint.SignField (report)
variable {μ h k₁ : V → Bool} {F R J : V → V → Prop} {g g₁ : V → Color}
  {p : V → Int} {A B : V → Prop} {C : (V → Prop) → (V → Prop) → Prop}
open Xinghan.Joint.Relative

def hit (F : V → V → Prop) (x y z : V) := F x y ∨ F y z ∨ F z x

theorem propagated (f : validFaces G fs) (d : realizes G (first g) F h)
    (t : CyclicFace fs x y z) (u : hit F x y z) :
    observed (paint g h) x y = (-observed g x y) % 3 := by
  obtain ⟨e,a,b⟩ := tri_edges f t
  by_cases i : F x y
  · exact negative d e i
  have k : first g x = first g y := by
    apply Classical.byContradiction
    intro l
    have o := restrict f d
    rcases u with w|w|w
    · exact i w
    · have j := (o.corner _ _ _ (rotate t) (o.only _ _ a w) (Ne.symm l)).mp w
      exact i ((o.symm _ _ e).mpr j)
    have j := (o.symm _ _ b).mp w
    exact i ((o.corner _ _ _ t l (o.only _ _ (G.symm b) j)).mpr j)
  unfold first at k
  rw [intact d e i]
  simp [observed,direction,k]

theorem report_rule (f : validFaces G fs) (a : Proper G.edge g)
    (d : realizes G (first g) F h) (t : CyclicFace fs x y z) :
    report (observed (paint g h)) x y z =
      if hit F x y z then -report (observed g) x y z else report (observed g) x y z := by
  have r := (colors_local f a).nonzero _ _ _ t
  unfold report turn
  unfold turn at r
  rw [show observed (paint g h) x z = observed (paint g h) z x from dir_symm _ _]
  have k := dir_symm (g z) (g x)
  change observed g z x = observed g x z at k
  by_cases b : hit F x y z
  · rw [ite_eq_left b]
    have p : hit F z x y := by unfold hit at *; grind only
    rw [propagated f d t b,propagated f d (rotate (rotate t)) p,k]
    split <;> split <;> omega
  rw [ite_eq_right b]
  obtain ⟨e,_,q⟩ := tri_edges f t
  rw [intact d e (fun w => b (.inl w)),intact d q (fun w => b (.inr (.inr w))),k]

end Xinghan.Joint.Repaint
