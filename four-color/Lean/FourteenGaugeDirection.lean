import FourteenGaugeLocal

/-! 不同二位颜色恰有三种非零差。标号 0 表示第一位相同，1 表示仅第二位相同，2 表示两位都变。 -/

namespace Xinghan.Joint.Gauge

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

open Xinghan.Joint.Eliminate
open Xinghan.Joint.Crossing (skip degree_drop)
open Xinghan.Euler (degreeSum)


def direction (a b : Color) : Int :=
  if a.1 = b.1 then 0 else if a.2 = b.2 then 1 else 2

theorem dir_symm (a b : Color) : direction a b = direction b a := by
  unfold direction
  grind only

theorem dir_range (a b : Color) : (direction a b) % 3 = direction a b := by
  unfold direction
  split
  · rfl
  split <;> rfl

theorem bit_unique {s t u : Bool} (a : s ≠ t) (b : s ≠ u) : t = u :=
  (Bool.eq_not_of_ne a.symm).trans (Bool.eq_not_of_ne b.symm).symm

theorem dir_injective {a b c : Color} (e : a ≠ b) (f : a ≠ c)
    (h : direction a b = direction a c) : b = c := by
  have l : a.1 = b.1 → a.2 ≠ b.2 := fun p q => e (Prod.ext p q)
  have m : a.1 = c.1 → a.2 ≠ c.2 := fun p q => f (Prod.ext p q)
  have r : a.1 ≠ b.1 → a.1 ≠ c.1 → b.1 = c.1 := bit_unique
  have t : a.2 ≠ b.2 → a.2 ≠ c.2 → b.2 = c.2 := bit_unique
  unfold direction at h
  exact Prod.ext (by grind only) (by grind only)

theorem different_turn {a b c : Int} (u : a%3 ≠ b%3) (v : b%3 ≠ c%3) (w : c%3 ≠ a%3) :
    (b-a)%3 = (a-c)%3 := by
  omega

def observed (p : V → Color) := fun x y => direction (p x) (p y)

theorem colors_local (f : validFaces G fs) {p : V → Color} (h : Proper G.edge p) :
    local_frames fs (observed p) := by
  have d (x y z : V) (t : CyclicFace fs x y z) :
      direction (p x) (p z) % 3 ≠ direction (p x) (p y) % 3 := by
    rw [dir_range,dir_range]
    obtain ⟨a,b,c⟩ := tri_edges f t
    exact fun r => h _ _ b (dir_injective (h _ _ a) (h _ _ c).symm r.symm)
  constructor
  · intro x y z m
    have k := d _ _ _ m
    unfold turn observed
    omega
  intro x y z m
  have r := d _ _ _ (rotate m)
  have k := d _ _ _ (rotate (rotate m))
  rw [dir_symm (p y) (p x)] at r
  rw [dir_symm (p z) (p y),dir_symm (p z) (p x)] at k
  unfold turn observed
  rw [dir_symm (p y) (p x)]
  exact different_turn (d _ _ _ m).symm k.symm r.symm

end Xinghan.Joint.Gauge
