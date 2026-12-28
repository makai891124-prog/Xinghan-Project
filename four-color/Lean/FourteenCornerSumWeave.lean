import FourteenCornerSumBook

/-! 任意一组角标。入边末端读数接出边起端，在选中的边上对穿，在其余边上同侧回接。 -/

namespace Xinghan.Joint.CornerSum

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

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

open AdjacencySum (simple link)
variable {r : V → Bool} {f₀ g₀ : V → Int}

open KernelMatrix (A)
open AdjacencySum (presents)
open StripFlow (sheet)
open Xinghan.Joint.Forms (constantOn dot probe)
open Xinghan.Joint.BinaryRows (works)
variable {P T : V → V → Int} {L : (V → V → Int) → Int} {J : Seat → V}

open DiskDual (diff)
variable {I R : Type} {z₀ : R} {F : V → V → R} {u₀ : V → I → Bool}
  {B C : V → R → Int} {g h : (I → Bool) → Int}


structure Weave (R V : Type) (fs : List (Face V)) (D : List (Edge V)) where
  base : V → R
  first : V → V → R
  last : V → V → R
  corner : ∀ x y z, CyclicFace fs x y z → last x y = first y z
  outside : ∀ x y, (x,y) ∉ fs.flatMap sides → first x y = base x ∧ last x y = base y
  cross : ∀ x y, link D x y → first x y = first y x ∧ last x y = last y x
  stay : ∀ x y, ¬ link D x y → first x y = last y x ∧ last x y = first y x

variable (C₀ : Weave R V fs D) (f : R → Int) (p₀ : V → Int)

def along (x y : V) := f (C₀.first x y) - f (C₀.last x y)

def paid (x y : V) :=
  (f (C₀.first x y) - f (C₀.base x)) * p₀ x - (f (C₀.last x y) - f (C₀.base y)) * p₀ y

theorem local_sum (x y z : V) (t : CyclicFace fs x y z) :
    paid C₀ f p₀ x y + paid C₀ f p₀ y z + paid C₀ f p₀ z x = 0 := by
  simp only [paid,C₀.corner _ _ _ t,C₀.corner _ _ _ (Gauge.rotate t),
    C₀.corner _ _ _ (Gauge.rotate (Gauge.rotate t))]
  omega

theorem price (x y : V) : paid C₀ f p₀ x y + paid C₀ f p₀ y x =
    A D x y * (along C₀ f x y * (p₀ x + p₀ y)) := by
  by_cases h : link D x y
  · obtain ⟨u,v⟩ := C₀.cross _ _ h
    simp only [A,mark,h,ite_true,Int.one_mul,paid,along,u,v]
    grind only
  obtain ⟨u,v⟩ := C₀.stay _ _ h
  simp only [A,mark,h,ite_false,Int.zero_mul,paid,u,v]
  omega

theorem no_price (x y : V) (h : (x,y) ∉ fs.flatMap sides) : paid C₀ f p₀ x y = 0 := by
  obtain ⟨r,t⟩ := C₀.outside x y h
  simp [paid,r,t]

end Xinghan.Joint.CornerSum
