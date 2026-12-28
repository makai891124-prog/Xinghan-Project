import FourteenThreeScalesShift

/-! 三进制递归编码。掩码即使留出空层，也只按实际启用的层数增长。 -/

namespace Xinghan.Joint.ThreeScales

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

open Xinghan.Joint.Gauge (parity)
variable {α β γ δ ι κ : Int} {q r n : Nat} {c₁ c₂ : Color}
open Xinghan.Joint.Lattice (Point norm drop push read tetra origin level peel plots)
variable {P Q : Point} {D E : List Bool}
open Xinghan.Joint.Scales (Names admissible width uses)
variable {N A B H₁ : Point}
open Xinghan.Joint.SectionPlane (prod)
variable {X Z : Pair}

def cons (a : Fin 3) (b : Fin (3^n)) : Fin (3^(n+1)) :=
  ⟨a.val+3*b.val,by rw [Nat.pow_succ]; omega⟩

def head (i : Fin (3^(n+1))) : Fin 3 := ⟨i.val%3,by omega⟩

def tail (i : Fin (3^(n+1))) : Fin (3^n) :=
  ⟨i.val/3,(Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.lt_of_lt_of_eq i.isLt (Nat.pow_succ 3 n))⟩

theorem split (a : Fin 3) (b : Fin (3^n)) :
    head (cons a b) = a ∧ tail (cons a b) = b := by
  constructor <;> apply Fin.ext <;> simp only [head,tail,cons] <;> omega

theorem join (a : Fin (3^(n+1))) : cons (head a) (tail a) = a :=
  Fin.ext (Nat.mod_add_div _ _)

def decode : (d : List Bool) → Pair → Fin (3^width d)
  | [],_ => ⟨0,by simp [width]⟩
  | false::d,P => decode d (lower P)
  | true::d,P => cons (digit P) (decode d (lower P))

def encode : (d : List Bool) → Fin (3^width d) → Pair
  | [],_ => (0,0)
  | false::d,i => raise (encode d i) 0
  | true::d,i => raise (encode d (tail (n:=width d) i)) (head (n:=width d) i).val

theorem separate (h : allowed D (cost X Z)) : decode D X ≠ decode D Z := by
  induction D generalizing X Z with
  | nil =>
    obtain ⟨n,u,_⟩ := h
    cases n <;> contradiction
  | cons b d ih =>
    intro e
    obtain ⟨n,i,j⟩ := h
    cases n with
    | zero =>
      change b = true at i
      subst b
      have k := congrArg (head (n:=width d)) e
      rw [decode,decode,(split _ _).1,(split _ _).1] at k
      exact read j k
    | succ n =>
      apply ih ⟨n,i,(descend j).2⟩
      cases b with
      | false => exact e
      | true =>
        have k := congrArg (tail (n:=width d)) e
        rwa [decode,decode,(split _ _).2,(split _ _).2] at k

theorem realize (D : List Bool) {i j : Fin (3^width D)} (e : i ≠ j) :
    allowed D (cost (encode D i) (encode D j)) := by
  induction D with
  | nil => exact False.elim (e (Fin.ext (by have := i.isLt; have := j.isLt; simp [width] at *; omega)))
  | cons b d ih =>
    cases b with
    | false => exact shift (ih e) 0
    | true =>
      rw [encode,encode]
      change Fin (3^(width d + 1)) at i j
      by_cases k : head i = head j
      · rw [k]
        exact shift (ih (fun b => e (by rw [← join i,← join j,b,k]))) _
      exact ⟨0,rfl,start k⟩

end Xinghan.Joint.ThreeScales
