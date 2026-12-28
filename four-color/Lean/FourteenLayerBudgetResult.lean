import FourteenLayerBudgetPair

/-! 把只含一张和只含两张的部分独立结算。任何单向删去手术在五张面时就有容量障碍。 -/

namespace Xinghan.Joint.LayerBudget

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

open IndependentFields (shift translate member)
open KernelThreads (tied)
open Probes (character)
open PairReading (read)
variable {t₀ : V → Bool} {χ : (V → Bool) → Int}

open Alternating (form realizes)
variable {f₁ : Face V} {D' : List (Edge V)}

open FacePair (flip)
open AdjacencySum (presents)
open TriangleMass (number)

open TriangleRatio (free)
open FaceExpansion (weight signed partition)
variable {f₂ : Face V}


noncomputable def singles (s : List V) (fs : List (Face V)) :=
  acc fs (fun f => weight s [f])

noncomputable def pairs (s : List V) : List (Face V) → Int
  | [] => 0
  | f::ts => acc ts (fun g => weight s [f,g]) + pairs s ts

theorem cost (nd : s.Nodup) (r : real s fs) :
    4 * singles s fs = (fs.length : Int) * weight s [] := by
  induction fs with
  | nil => simp [singles,acc]
  | cons f fs ih =>
    have h := ih (fun g m => r g (List.mem_cons_of_mem _ m))
    change 4 * (weight s [f] + singles s fs) = _
    rw [Int.mul_add,single nd (r _ List.mem_cons_self),h,List.length_cons,Int.natCast_succ,
        Int.add_mul,Int.one_mul,Int.add_comm]

theorem obstruction (nd : s.Nodup) (r : real s fs) (n : 5 ≤ fs.length) :
    weight s [] < singles s fs := by
  have h := cost nd r
  have b : 0 < weight s [] := Alternating.exists_zero _ _
  have k := Int.mul_le_mul_of_nonneg_right (show (5 : Int) ≤ fs.length by omega) (Int.le_of_lt b)
  omega

theorem width (nd : s.Nodup) (i : valid s f₁) (r : real s fs) :
    (fs.length : Int) * weight s [] ≤ 16 * acc fs (fun f => weight s [f₁,f]) := by
  induction fs with
  | nil => simp [acc]
  | cons f fs ih =>
    have h := ih (fun g m => r g (List.mem_cons_of_mem _ m))
    have k := two nd i (r _ List.mem_cons_self)
    change _ ≤ 16 * (weight s [f₁,f] + acc fs (fun g => weight s [f₁,g]))
    rw [List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem enough (nd : s.Nodup) (r : real s fs) :
    (fs.length : Int) * (fs.length - 1 : Int) * weight s [] ≤ 32 * pairs s fs := by
  induction fs with
  | nil => simp [pairs]
  | cons f fs ih =>
    have u : real s fs := fun g m => r g (List.mem_cons_of_mem _ m)
    have h := ih u
    have k := width nd (r _ List.mem_cons_self) u
    rw [pairs,List.length_cons,Int.natCast_succ]
    have q (n z : Int) : (n+1)*(n+1-1)*z = n*(n-1)*z + 2*(n*z) := by grind only
    rw [q]
    omega

theorem excess (nd : s.Nodup) (r : real s fs) :
    3 * weight s [] ≤ 8 * (weight s [] - singles s fs + pairs s fs) := by
  have h := enough nd r
  have u := cost nd r
  have b : 0 < weight s [] := Alternating.exists_zero _ _
  let n := (fs.length : Int)
  have k : 0 ≤ (n-4)*(n-5) := by
    by_cases j : n ≤ 4
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  have v := Int.mul_nonneg k (Int.le_of_lt b)
  have q (n z : Int) : (n-4)*(n-5)*z = n*(n-1)*z - 8*(n*z) + 20*z := by grind only
  rw [q] at v
  unfold n at v
  omega

end Xinghan.Joint.LayerBudget
