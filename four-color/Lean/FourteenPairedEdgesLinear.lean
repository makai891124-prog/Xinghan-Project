import FourteenCornerSumResult

/-! 只有出现在实边上的角标对需要求和。所有对称且对角为零的读数都给出偶数。 -/

namespace Xinghan.Joint.PairedEdges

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

open CornerSum (Weave)
variable {M : Weave R V fs D} {weight : R → R → Int}


def unordered (weight : R → R → Int) :=
  (∀ a, weight a a = 0) ∧ ∀ a b, weight a b = weight b a

def value (M : Weave R V fs D) (weight : R → R → Int) (x y : V) :=
  weight (M.first x y) (M.last x y)

theorem mul (D : List (Edge V)) (k : Int) (W : V → V → Int) :
    total D (fun x y => k * W x y) = k * total D W := by
  exact sum_scale D (fun e => W e.1 e.2) k

noncomputable def rest (weight : R → R → Int) (a b x y : R) :=
  if CornerSum.pair a b x y then 0 else weight x y

theorem shrink (h : unordered weight) (a b : R) : unordered (rest weight a b) := by
  constructor
  · intro x; simp [rest,h.1]
  intro x y
  have s : CornerSum.pair a b x y ↔ CornerSum.pair a b y x := by unfold CornerSum.pair; grind
  rw [rest,rest,s,h.2 x y]

theorem decompose (h : unordered weight) (a b x y : R) :
    weight x y = rest weight a b x y + weight a b * mark (CornerSum.pair a b x y) := by
  by_cases n : CornerSum.pair a b x y
  · simp only [rest,mark,n,ite_true,Int.zero_add,Int.mul_one]
    rcases n with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact h.2 _ _
  simp [rest,mark,n]

theorem linear (M : Weave R V fs D) (h : unordered weight) (a b : R) :
    total D (value M weight) =
      total D (value M (rest weight a b)) + weight a b *
      total D (fun x y => mark (CornerSum.pair a b (M.first x y) (M.last x y))) := by
  rw [← mul,← total_add]
  exact total_on fun x y _ => decompose h a b (M.first x y) (M.last x y)

end Xinghan.Joint.PairedEdges
