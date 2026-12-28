import FourteenDiskDualWhole

/-! 按有向边读面势。缺席的一侧用零补齐，所以外边界也有两侧读数。 -/

namespace Xinghan.Joint.DiskDual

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


noncomputable def pad (E : List (Edge V)) (T : V → V → Int) (x y : V) :=
  if (x,y) ∈ E then T x y else 0

theorem single (nd : E.Nodup) (P : V → V → Int) (x y : V) :
    total E (fun a b => P a b * unitOf (a=x ∧ b=y)) = pad E P x y := by
  by_cases m : (x,y) ∈ E
  · have h : ∀ e ∈ E, e ≠ (x,y) → P e.1 e.2 * unitOf (e.1=x ∧ e.2=y) = 0 := by
      rintro ⟨a,b⟩ _ n
      have w : ¬(a=x ∧ b=y) := fun e => n (Prod.ext e.1 e.2)
      simp [unitOf,w]
    rw [total,Xinghan.SignCube.sum_single nd m h]
    simp [pad,unitOf,m]
  have a : ∀ e ∈ E, P e.1 e.2 * unitOf (e.1=x ∧ e.2=y) = 0 := by
    rintro ⟨a,b⟩ i
    have w : ¬(a=x ∧ b=y) := fun t => m ((show (a,b) = (x,y) from Prod.ext t.1 t.2) ▸ i)
    simp [unitOf,w]
  rw [total,sum_zero a]
  simp [pad,m]

theorem difference (nd : E.Nodup) (P : V → V → Int) (x y : V) :
    dot E P (unitEdge x y) = pad E P x y - pad E P y x := by
  unfold dot unitEdge
  simp only [Int.mul_sub,total_sub]
  rw [single nd P]
  have k : (fun a b => P a b * unitOf (b=x ∧ a=y)) =
      fun a b => P a b * unitOf (a=y ∧ b=x) := by funext a b; rw [and_comm]
  rw [k,single nd P]

theorem restricted (h : constantOn fs P) : constantOn fs (pad (fs.flatMap sides) P) := by
  intro x y z i
  simp only [pad,ite_eq_left (CutPath.mem i),ite_eq_left (CutPath.mem (Gauge.rotate i)),h x y z i]

theorem simple_delta (d : simple D) (p : V → Bool) (x y : V) :
    dot D (fun a b => one (p a) - one (p b)) (unitEdge x y) =
      A D x y * (one (p x) - one (p y)) := by
  rw [difference d.1]
  unfold A link mark pad
  by_cases u : (x,y) ∈ D
  · simp [u,d.2 x y u]
  by_cases r : (y,x) ∈ D <;> simp [u,r] <;> omega

end Xinghan.Joint.DiskDual
