import FourteenPhaseMassResult

/-! 五位记录的带权观测可先按联合读数分组，再乘每组所含的真实内部实现数。 -/

namespace Xinghan.Joint.JointSign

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
open OuterKernel (trace)
open TwinNumbers (beside beyond)
open StripFlow (sheet)
open SquareTurn (readOne)
variable {α : Type} {F : α → Int} {p q r t t' : V → Bool} {f g : Face V}

open Xinghan.Fixed (Wheel pos)
open Xinghan.Shadow (atSeat next)
open SquareTurn (compatible)
open Chambers (tri)
open TwinField (patch)
variable {Z U : Seat → V} {ρ τ : Seat → Bool} {i₁ i₂ : Seat}

open RimPhase (state fringe phase roll tick track rooted)
open IndependentFields (shift translate member)
open SignedSum (acc mark)
variable {k₀ : Nat} {P : V → Prop} {X : Type}

open PhaseSteps (opposite feasible)
open Xinghan.Fixed (switchCube cube_nodup)
open AgreeSwitch (flipAt)
variable {P₃ : List X} {F' H' : X → Int}

open SignedSum (change marked nn factor exchange)
open PhaseMass (mass)
variable {F : (Seat → Bool) → Int} {P₄ : (Seat → Bool) → Prop} {is : List Seat}

def places : List Seat := [.p,.q,.r,.s,.t]

noncomputable def cube := switchCube places

theorem no_repeat : cube.Nodup := cube_nodup (by simp [places])

theorem member (ρ : Seat → Bool) : ρ ∈ cube :=
  Xinghan.Fixed.cube_total (fun i => by cases i <;> simp [places]) _

noncomputable def value (G : Graph V) (l : List V) (Y Z : Seat → V) (F : (Seat → Bool) → Int) :=
  acc (switchCube l) (fun p => acc (switchCube l) fun q =>
    mark (state G Y p q) * F (phase Z p q))

theorem point (A : Prop) (ρ : Seat → Bool) (F : (Seat → Bool) → Int) :
    mark A * F ρ = acc cube (fun τ => F τ * mark (A ∧ ρ = τ)) := by
  by_cases a : A
  · have k : acc cube (fun τ => mark (A ∧ ρ = τ)) = 1 :=
      AngleCount.single no_repeat _ ρ (member ρ) ⟨a,rfl⟩ (fun _ _ b => b.2.symm)
    have u : mark A = 1 := by simp [mark,a]
    rw [u,Int.one_mul]
    calc
      _ = F ρ * acc cube (fun τ => mark (A ∧ ρ = τ)) := by rw [k,Int.mul_one]
      _ = _ := by
        rw [← factor]
        apply change
        intro τ _
        by_cases d : ρ = τ
        · rw [d]
        simp [mark,d]
  have k : mark A = 0 := by simp [mark,a]
  rw [k,Int.zero_mul]
  exact (SignedSum.zero fun _ _ => by simp [mark,a]).symm

theorem expand (G : Graph V) (l : List V) (Y Z : Seat → V) (F : (Seat → Bool) → Int) :
    value G l Y Z F = acc cube (fun ρ => F ρ * mass G l Y Z ρ) := by
  unfold value
  have k (p : V → Bool) :
      acc (switchCube l) (fun q => mark (state G Y p q) * F (phase Z p q)) =
      acc cube (fun ρ => F ρ * acc (switchCube l) fun q =>
        mark (state G Y p q ∧ phase Z p q = ρ)) := by
    rw [show (fun q => mark (state G Y p q) * F (phase Z p q)) =
      (fun q => acc cube fun ρ => F ρ * mark (state G Y p q ∧ phase Z p q = ρ))
      from funext fun q => point _ _ F,exchange]
    exact change fun _ _ => factor _ _ _
  simp only [k]
  rw [exchange]
  exact change fun _ _ => factor _ _ _

end Xinghan.Joint.JointSign
