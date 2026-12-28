import FourteenSignedSumRows

/-! 边集和两簇顶点读数的消元顺序可以交换。每个顶点在所有边上始终只取一个值。 -/

namespace Xinghan.Joint.SignedSum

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


def ones (_ _ : V) : Int := 1

noncomputable def opposite (p : V → Bool) (_ y : V) := one (p y)

def closed (D : List (Edge V)) := balanced D ones

def kernel (D : List (Edge V)) (p : V → Bool) := balanced D (opposite p)

noncomputable def equation (p q t : V → Bool) (x y : V) :=
  1 + atEnd (opposite p) q x y + atEnd ones t x y

noncomputable def count (s : List V) (E : List (Edge V)) (p : V → Bool) :=
  acc (switchCube s) fun q => acc (switchCube s) fun t => mark (evenEdges E (equation p q t))

noncomputable def term (D : List (Edge V)) (p : V → Bool) :=
  (-1 : Int) ^ D.length * mark (closed D) * mark (kernel D p)

noncomputable def slice (E : List (Edge V)) (p : V → Bool) :=
  acc (parts E) (fun D => term D p)

theorem value (D : List (Edge V)) (p q t : V → Bool) :
    phase (total D (equation p q t)) =
      (-1 : Int) ^ D.length * phase (total D (atEnd (opposite p) q)) *
        phase (total D (atEnd ones t)) := by
  unfold equation
  rw [total_add,total_add,repeat_one,split,split,sign]

theorem fixed_edges (a : inside s D) (nd : s.Nodup) (p : V → Bool) :
    acc (switchCube s) (fun q => acc (switchCube s) (fun t =>
      phase (total D (equation p q t)))) =
      4 ^ s.length * term D p := by
  have u (q : V → Bool) : acc (switchCube s) (fun t => phase (total D (equation p q t))) =
      ((-1 : Int) ^ D.length * (2 ^ s.length * mark (closed D))) *
        phase (total D (atEnd (opposite p) q)) := by
    simp only [value]
    rw [factor,vertices a nd]
    unfold closed
    ac_rfl
  simp only [u]
  rw [factor,vertices a nd]
  have sq : (4 : Int) ^ s.length = 2 ^ s.length * 2 ^ s.length :=
    by rw [← Int.mul_pow]; rfl
  rw [sq]
  unfold term closed kernel
  ac_rfl

theorem dual (a : inside s E) (nd : s.Nodup) (p : V → Bool) :
    2 ^ E.length * count s E p = 4 ^ s.length * slice E p := by
  unfold count slice
  rw [← factor,← factor]
  have h (q : V → Bool) : 2 ^ E.length * acc (switchCube s)
      (fun t => mark (evenEdges E (equation p q t))) =
      acc (parts E) (fun D => acc (switchCube s) fun t => phase (total D (equation p q t))) := by
    rw [← factor]
    simp only [← orthogonal]
    exact exchange _ _ _
  simp only [h]
  rw [exchange]
  apply change
  intro D m
  exact fixed_edges (fun x y u => a x y ((selected.mp m).subset u)) nd p

end Xinghan.Joint.SignedSum
