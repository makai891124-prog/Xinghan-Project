import FourteenKernelThreadsResult

/-! 任何边表都给一个二元符号读数。交换两份输入或翻转一条边都不改变它，同一份输入读两次恒给正号。 -/

namespace Xinghan.Joint.Alternating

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


noncomputable def form (D : List (Edge V)) (p q : V → Bool) :=
  phase (total D (atEnd (opposite p) q))

theorem exchanged (D : List (Edge V)) (p q : V → Bool) : form D p q = form D q p := by
  unfold form
  apply congrArg phase
  apply total_on
  intro x y _
  simp only [atEnd,opposite]
  ac_rfl

theorem append (D E : List (Edge V)) (p q : V → Bool) :
    form (D ++ E) p q = form D p q * form E p q := by
  rw [form,total_append,SignedSum.split]
  rfl

theorem both (D : List (Edge V)) (p : V → Bool) : form D p p = 1 := by
  induction D with
  | nil => rfl
  | cons e D ih =>
    obtain ⟨x,y⟩ := e
    unfold form at *
    rw [total_cons,SignedSum.split,ih,Int.mul_one]
    simp only [phase,atEnd,opposite,Int.mul_comm (one (p x))]
    split <;> omega

theorem sign (D : List (Edge V)) (p q : V → Bool) : form D p q = 1 ∨ form D p q = -1 := by
  unfold form phase
  split <;> simp

theorem square (D : List (Edge V)) (p q : V → Bool) : form D p q * form D p q = 1 := by
  rcases sign D p q with h|h <;> rw [h] <;> rfl

theorem split_right (D : List (Edge V)) (p q r : V → Bool) :
    form D p (shift q r) = form D p q * form D p r := by
  unfold form
  rw [← SignedSum.split,← total_add]
  have u (i j : V) : one (shift q r i) * one (p j) % 2 =
      (one (q i) * one (p j) + one (r i) * one (p j)) % 2 := by
    rw [← Int.add_mul,Int.mul_emod,Int.mul_emod (_ + _),shift,Probes.xor_add,Int.add_comm]
  have h (x y : V) : atEnd (opposite p) (shift q r) x y % 2 =
      (atEnd (opposite p) q x y + atEnd (opposite p) r x y) % 2 := by
    have := u x y
    have := u y x
    simp only [atEnd,opposite]
    omega
  simp only [phase,Probes.total_mod D h]

theorem split_left (D : List (Edge V)) (p q r : V → Bool) :
    form D (shift p q) r = form D p r * form D q r := by
  rw [exchanged,split_right,exchanged D r p,exchanged D r q]

theorem char (D : List (Edge V)) (p : V → Bool) : character (form D p) :=
  ⟨sign D p,split_right D p⟩

end Xinghan.Joint.Alternating
