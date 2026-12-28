import FourteenSignedSumBasic

/-! 在每条边上一次求和消去选取位。保留整数，不除以二的幂。 -/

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


def phase (a : Int) : Int := if a % 2 = 0 then 1 else -1

theorem split (a b : Int) : phase (a + b) = phase a * phase b := by
  unfold phase
  split <;> split <;> split <;> omega

theorem repeat_one (D : List (Edge V)) : total D (fun _ _ => 1) = D.length := by
  induction D with
  | nil => rfl
  | cons e D ih => cases e; simp [total_cons,ih,Int.add_comm]

theorem sign (n : Nat) : phase n = (-1 : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.natCast_succ,split,ih,Int.pow_succ]; rfl

def evenEdges (E : List (Edge V)) (W : V → V → Int) := ∀ x y, (x,y) ∈ E → W x y % 2 = 0

theorem orthogonal (E : List (Edge V)) (W : V → V → Int) :
    acc (parts E) (fun D => phase (total D W)) =
      2 ^ E.length * mark (evenEdges E W) := by
  induction E with
  | nil => simp [parts,acc,phase,total,mark,evenEdges]
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    have step : evenEdges ((x,y)::E) W ↔ W x y % 2 = 0 ∧ evenEdges E W := by
      simp [evenEdges,List.mem_cons,or_imp,forall_and]
    change ((parts ((x,y)::E)).map (fun D => phase (total D W))).sum = _
    rw [parts,List.map_append,List.sum_append,List.map_map]
    simp only [Function.comp_def,total_cons,split]
    rw [sum_scale]
    change acc _ _ + phase (W x y) * acc _ _ = _
    rw [ih,List.length_cons,Int.pow_succ,step]
    by_cases h : W x y % 2 = 0 <;> simp [phase,mark,h] <;> split <;> omega

end Xinghan.Joint.SignedSum
