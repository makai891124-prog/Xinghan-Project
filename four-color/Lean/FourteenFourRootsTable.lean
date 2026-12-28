import FourteenFourRootsPair

/-! 固定 AC、BD 根，在任意 AB、CD 两簇上作交叠测量。答数等于两端身份的乘积。 -/

namespace Xinghan.Joint.FourRoots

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
open Xinghan.Joint.Area (reversed negative)
open Xinghan.Joint.Directed (path)
variable {L M N : V → Prop} {p q : V → Int}
open Xinghan.Joint.StripFlow
open Xinghan.Joint.RootAxis
open Xinghan.Joint.Completion (tones)
open Xinghan.Kempe (Link Two)
variable {g : V → Color}
open Xinghan.Joint.RootCurrent
open Xinghan.Joint.PairMeter (value)
variable {K : V → Prop}

noncomputable def overlap (G : Graph V) (v : V) (Y : Seat → V) (fs : List (Face V))
    (g : V → Color) (a d : V) :=
  value fs (ac G v Y g) (bd G v Y g) (ab G v g a) (cd G v g d)

theorem table (m : sheet G v Y fs) (e : Panel G v Y l tones g)
    (h : bd G v Y g (Y .t))
    (u : (fs.flatMap sides).Perm (border Y ++ D ++ D.map Prod.swap)) (a d : V) :
    total D (overlap G v Y fs g a d) =
    if ab G v g a (Y .r) ∧ cd G v g d (Y .s) then 1 else 0 := by
  obtain ⟨q,r,s₁,t⟩ := anchor e
  have j : ¬ cd G v g d (Y .q) := fun b => apart q b rfl
  have k : ¬ cd G v g d (Y .r) := fun b => apart r b rfl
  have i : ¬ ab G v g a (Y .s) := fun b => apart b s₁ rfl
  have n : ¬ ab G v g a (Y .t) := fun b => apart b t rfl
  have f : ¬cross (ab G v g a) (cd G v g d) (Y .q) (Y .r) := by simp [cross,j,k]
  have z : ¬cross (ab G v g a) (cd G v g d) (Y .s) (Y .t) := by simp [cross,i,n]
  unfold overlap
  rw [PairMeter.joint m (regions m g) (linked e h) (cover m a d g) u f z]
  simp [PairMeter.jump,k]

theorem root_unit (m : sheet G v Y fs) (e : Panel G v Y l tones g)
    (h : bd G v Y g (Y .t))
    (u : (fs.flatMap sides).Perm (border Y ++ D ++ D.map Prod.swap)) :
    total D (overlap G v Y fs g (Y .q) (Y .s)) = 1 := by
  rw [table m e h u]
  exact ite_eq_left ⟨(anchor e).2.1,(anchor e).2.2.1⟩

theorem forced_unit (m : sheet G v Y fs) (e : Panel G v Y l tones g)
    (bad : ¬DoubleUse G v)
    (u : (fs.flatMap sides).Perm (border Y ++ D ++ D.map Prod.swap)) :
    total D (overlap G v Y fs g (Y .q) (Y .s)) = 1 :=
  root_unit m e (locations e bad).back u

end Xinghan.Joint.FourRoots
