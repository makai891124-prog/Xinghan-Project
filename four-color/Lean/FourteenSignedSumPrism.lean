import FourteenSignedSumEliminate

/-! 第三位只记录所在的层。一条边或者在同一层分开两个名字，或者连接两层的同一名字。 -/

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


def layer (p q t : V → Bool) (x : V) := t x ^^ (p x || q x)
def label (p q : V → Bool) (x : V) : Color := (p x,q x)
def base (p q : V → Bool) (x : V) := p x || q x

theorem xor_read (a b : Bool) : (one (a ^^ b) - one a - one b) % 2 = 0 := by
  cases a <;> cases b <;> rfl

theorem distinct (a b : Bool) : (one a + one b) % 2 = 1 ↔ a ≠ b := by
  cases a <;> cases b <;> simp [one]

theorem coefficients (a b c d : Bool) :
    (one c * one b + one d * one a + one (a || c) + one (b || d)) % 2 = 1 ↔
      (a,c) ≠ (b,d) := by
  cases a <;> cases b <;> simp [show one false = 0 from rfl,show one true = 1 from rfl,
    ne_eq,Prod.mk.injEq]
  all_goals try rw [show (¬ c = d) ↔ _ from (distinct c d).symm]
  all_goals omega

theorem prism (p q t : V → Bool) (x y : V) :
    equation p q t x y % 2 = 0 ↔
      (layer p q t x = layer p q t y ↔ label p q x ≠ label p q y) := by
  have h := coefficients (p x) (p y) (q x) (q y)
  have f := distinct (layer p q t x) (layer p q t y)
  have g := xor_read (t x) (p x || q x)
  have u := xor_read (t y) (p y || q y)
  have r : layer p q t x = layer p q t y ↔ ¬ (one (layer p q t x) + one (layer p q t y)) % 2 = 1 := by rw [f]; simp
  rw [r,← show _ ↔ label p q x ≠ label p q y from h]
  simp only [equation,atEnd,ones,opposite,Int.mul_one,layer]
  omega

def proper (E : List (Edge V)) (p q : V → Bool) := ∀ x y, (x,y) ∈ E → label p q x ≠ label p q y

theorem lift (h : proper E p q) : evenEdges E (equation p q (base p q)) := by
  intro x y m
  rw [prism]
  simp [layer,base,h x y m]

theorem lower (h : evenEdges E (equation p q t)) :
    proper E p (fun z => q z ^^ layer p q t z) := by
  intro x y m eq
  have r := (prism p q t x y).mp (h x y m)
  simp only [label,ne_eq,Prod.mk.injEq] at eq r
  rw [eq.1] at r
  by_cases k : layer p q t x = layer p q t y
  · exact (r.mp k) ⟨rfl,by simpa [k] using eq.2⟩
  · have a : q x = q y := Classical.byContradiction fun w => k (r.mpr fun b => w b.2)
    exact k (by simpa [a] using eq.2)

end Xinghan.Joint.SignedSum
