import FourteenPairMeterValue

/-! 第一对簇给出两个端口，第二对簇以自己的单位测量两端之间的落差。 -/

namespace Xinghan.Joint.PairMeter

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
variable {K : V → Prop}

theorem joint (m : sheet G v Y fs) (b : banks fs L M) (y : ports Y L M)
    (c : banks fs N K) (u : (fs.flatMap sides).Perm (border Y ++ D ++ D.map Prod.swap))
    (a : ¬ cross N K (Y .q) (Y .r)) (d : ¬ cross N K (Y .s) (Y .t)) :
    total D (value fs L M N K) = jump N K (Y .r) (Y .s) := by
  obtain ⟨p,k⟩ := build m c
  have i : p (Y .q) = p (Y .r) := k.off (m.wheel.edge .q) a
  have j : p (Y .s) = p (Y .t) := k.off (m.wheel.edge .s) d
  have f : p (Y .s) - p (Y .r) = jump N K (Y .r) (Y .s) := k _ _ (m.wheel.edge .r)
  rw [test m k u,endpoint_diff m b y u p,← f]
  unfold startAt endAt
  split <;> split <;> omega

theorem unit (m : sheet G v Y fs) (b : banks fs L M) (y : ports Y L M)
    (c : banks fs N K) (u : (fs.flatMap sides).Perm (border Y ++ D ++ D.map Prod.swap))
    (q : N (Y .q)) (r : N (Y .r)) (s₁ : K (Y .s)) (t : K (Y .t)) :
    total D (value fs L M N K) = 1 := by
  have a : ¬ cross N K (Y .q) (Y .r) := fun h =>
    h.elim (fun i => c.apart _ r i.2) (fun i => c.apart _ q i.1)
  have d : ¬ cross N K (Y .s) (Y .t) := fun h =>
    h.elim (fun i => c.apart _ i.1 s₁) (fun i => c.apart _ i.2 t)
  rw [joint m b y c u a d]
  simp [jump,r,s₁]

theorem zero (m : sheet G v Y fs) (b : banks fs L M) (y : ports Y L M)
    (c : banks fs N K) (u : (fs.flatMap sides).Perm (border Y ++ D ++ D.map Prod.swap))
    (a : ¬ cross N K (Y .q) (Y .r)) (d : ¬ cross N K (Y .s) (Y .t))
    (h : ¬ cross N K (Y .r) (Y .s)) :
    total D (value fs L M N K) = 0 := by
  rw [joint m b y c u a d]
  unfold jump
  unfold cross at h
  grind only

end Xinghan.Joint.PairMeter
