import FourteenPairReadingProjections

/-! 把三种读法放在同一批合法着色上相加，每一项的系数完全由两点是否同色决定。 -/

namespace Xinghan.Joint.PairReading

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

open IndependentFields (shift translate)
variable {χ : (V → Bool) → Int} {F : (V → Bool) → Int}

open Probes (character weighted coefficient)
open TriangleMass (tight number)
open Chambers (net)
open AdjacencySum (presents)
variable {B : (V → Bool) → (V → Bool) → Int}


theorem plus (s : List V) (E : List (Edge V)) (B C : (V → Bool) → (V → Bool) → Int) :
    sample s E (fun p q => B p q + C p q) = sample s E B + sample s E C := by
  simp only [sample,acc,Int.add_mul,sum_add]

theorem times (s : List V) (E : List (Edge V)) (k : Int) (B : (V → Bool) → (V → Bool) → Int) :
    sample s E (fun p q => k * B p q) = k * sample s E B := by
  simp only [sample,Int.mul_assoc,SignedSum.factor]

theorem total (s : List V) (E : List (Edge V)) : sample s E (fun _ _ => 1) = number s E := by
  simp [sample,TriangleMass.number,IndependentFields.completions]

noncomputable def together (s : List V) (E : List (Edge V)) (x y : V) :=
  sample s E (fun p q => mark (label p q x = label p q y))

theorem sum_three (nd : s.Nodup) (E : List (Edge V)) (x y : V) :
    3 * sample s E (fun p _ => read x y p) + number s E = 4 * together s E x y := by
  have v : sample s E (fun p q => (read x y p + read x y q + read x y (shift p q)) + 1) =
      sample s E (fun p q => 4 * mark (label p q x = label p q y)) := by
    simp only [identify,Int.sub_add_cancel]
  rw [plus,plus,plus,total,swap,shear nd,times] at v
  unfold together
  omega

theorem weight (a : Supports G s) (m : net G) (u : tight G s) (j : presents G E)
    (h : character χ) :
    4 ^ s.length * coefficient s E χ = 2 ^ (E.length + 1) * sample s E (fun p _ => χ p) := by
  rw [Probes.exact a.1 h,weighted,sample,← SignedSum.factor,← SignedSum.factor]
  apply SignedSum.change
  intro p _
  rw [SignedSum.factor]
  change _ = _ * (χ p * IndependentFields.completions s E p)
  rw [Int.mul_left_comm,TriangleMass.per_field a m u j,Int.mul_left_comm]

theorem together_count (a : Supports G s) (m : net G) (u : tight G s) (j : presents G E)
    (x y : V) : 4 ^ s.length * (3 * coefficient s E (read x y) + Z s E) =
      2 ^ (E.length + 1) * (4 * together s E x y) := by
  rw [← sum_three a.1,Int.mul_add,Int.mul_left_comm,weight a m u j (char x y),
    TriangleMass.exact_count a m u j]
  rw [Int.mul_left_comm,Int.mul_add]

end Xinghan.Joint.PairReading
