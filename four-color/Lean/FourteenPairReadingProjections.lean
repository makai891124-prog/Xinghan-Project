import FourteenProbesBound

/-! 取两点间的符号积。三种一位投影的和能判别原来的两个四值名是否完全相同。 -/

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


def read (x y : V) (p : V → Bool) : Int := if p x = p y then 1 else -1

theorem composed (x y : V) (p q : V → Bool) :
    read x y (shift p q) = read x y p * read x y q := by
  unfold read shift
  by_cases u : p x = p y
  · simp [u]
  have w := IndependentFields.alternate u (q x) (q y)
  split <;> split <;> grind

theorem char (x y : V) : character (read x y) :=
  ⟨fun p => by unfold read; split <;> simp,composed x y⟩

theorem identify (x y : V) (p q : V → Bool) :
    read x y p + read x y q + read x y (shift p q) =
      4 * mark (label p q x = label p q y) - 1 := by
  rw [composed]
  simp only [read,mark,label,Prod.mk.injEq]
  split <;> split <;> simp_all

theorem same (s : List V) (D : List (Edge V)) :
    Probes.silent s D (read x y) ↔ ∀ p ∈ switchCube s, kernel D p → p x = p y := by
  have f (p : V → Bool) : read x y p = 1 ↔ p x = p y := by
    unfold read
    split <;> simp [*]
  simp only [Probes.silent,f]

noncomputable def sample (s : List V) (E : List (Edge V))
    (B : (V → Bool) → (V → Bool) → Int) :=
  acc (switchCube s) (fun p => acc (switchCube s) fun q => B p q * mark (proper E p q))

theorem swap (s : List V) (E : List (Edge V)) (F : (V → Bool) → Int) :
    sample s E (fun _ q => F q) = sample s E (fun p _ => F p) := by
  unfold sample
  rw [exchange]
  have h (p q : V → Bool) : proper E q p ↔ proper E p q := by
    simp only [proper,label,Prod.mk.injEq,ne_eq,and_comm]
  simp only [h]

theorem shear (nd : s.Nodup) (E : List (Edge V)) (F : (V → Bool) → Int) :
    sample s E (fun p q => F (shift p q)) = sample s E (fun p _ => F p) := by
  rw [← swap]
  apply SignedSum.change
  intro p m
  rw [← translate nd m (fun q => F q * mark (proper E p q))]
  have h (q : V → Bool) : proper E p (shift p q) ↔ proper E p q := by
    rw [← IndependentFields.same,← IndependentFields.same]
    constructor <;> intro k x y e u <;> have r := k x y e u <;> simpa [shift,u] using r
  simp only [h]

end Xinghan.Joint.PairReading
