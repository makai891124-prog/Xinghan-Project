import FourteenKernelThreadsPattern

/-! 对整张核同时量化。负项中总有一条选中的边，两个端点在所有核读数下都相同。 -/

namespace Xinghan.Joint.KernelThreads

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

variable {φ : I → V → Bool} {ψ : I → V → V → Int}


def tied (D : List (Edge V)) (x y : V) := ∀ p, kernel D p → p x = p y

def family (D : List (Edge V)) (i : {p : V → Bool // kernel D p}) := i.val

theorem identical (D : List (Edge V)) (x y : V) :
    pattern (family D) x y = (fun _ => false) ↔ tied D x y := by
  constructor
  · intro e p h
    have k := congrFun e ⟨p,h⟩
    change (p x ^^ p y) = false at k
    cases u : p x <;> cases v : p y <;> simp_all
  intro e
  funext i
  simp [pattern,family,e i.val i.property]

theorem parity (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (c : closed D) :
    total D (fun x y => mark (tied D x y)) % 2 = (D.length : Int) % 2 := by
  let g : ({p : V → Bool // kernel D p} → Bool) → Int := fun b => 1 - mark (b = fun _ => false)
  have r := even (φ := family D) w j d u c (fun i => i.property) g (by simp [g,mark])
  simp only [g,identical,total_sub,repeat_one] at r
  omega

theorem negative (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (c : closed D) (o : D.length % 2 = 1) :
    ∃ x y, (x,y) ∈ D ∧ ∀ p, kernel D p → p x = p y := by
  apply Classical.byContradiction
  intro k
  have r := parity w j d u c
  have h : total D (fun x y => mark (tied D x y)) = 0 := by
    rw [← total_zero D]
    apply total_on
    intro x y i
    simp [mark,show ¬ tied D x y from fun e => k ⟨x,y,i,e⟩]
  omega

end Xinghan.Joint.KernelThreads
