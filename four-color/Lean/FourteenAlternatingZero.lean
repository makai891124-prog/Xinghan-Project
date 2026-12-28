import FourteenAlternatingBasic

/-! 在支撑内与一切读数配对都给正号，恰好落在核中。核里不可分的一对恰能由一份向量的配对读出。 -/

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


theorem scalar (a : inside s D) (nd : s.Nodup) (p : V → Bool) :
    acc (switchCube s) (form D p) = 2 ^ s.length * mark (kernel D p) :=
  vertices a nd (opposite p)

theorem constant (s : List V) (nd : s.Nodup) :
    acc (switchCube s) (fun _ => 1) = 2 ^ s.length := by
  have k : kernel ([] : List (Edge V)) (fun _ => false) := fun _ => rfl
  have r := scalar (D := []) (by simp [inside]) nd (fun _ => false)
  rw [show mark (kernel _ _) = 1 from (by simp [k,mark]),Int.mul_one] at r
  exact r

theorem iff_kernel (a : inside s D) (nd : s.Nodup) (p : V → Bool) :
    kernel D p ↔ ∀ q ∈ switchCube s, form D p q = 1 := by
  constructor
  · intro h q _
    simp [form,phase,Cancellation.pair a nd h q]
  intro h
  have k := SignedSum.change (g := fun _ => 1) h
  rw [scalar a nd,constant _ nd] at k
  by_cases n : kernel D p
  · exact n
  have e : 0 < (2 : Int) ^ s.length := Int.pow_pos (by decide)
  rw [show mark (kernel D p) = 0 by simp [mark,n],Int.mul_zero] at k
  omega

theorem exists_zero (s : List V) (D : List (Edge V)) : 0 < size s D := by
  have z : kernel D (fun _ => false) := by
    intro x
    simp [row,opposite,one,total_zero]
  exact (positive fun _ _ => marked _).mpr
    ⟨fun _ => false,member.mpr fun _ _ => rfl,(yes _).mpr z⟩

theorem match_zero (nd : s.Nodup) (k : character χ) (W : (V → Bool) → Int) (h : character W)
    (n : ¬∀ q ∈ switchCube s, χ q = W q) :
    acc (switchCube s) (fun q => χ q * W q) = 0 := by
  have f : ∃ q ∈ switchCube s, χ q ≠ W q := by
    exact Classical.byContradiction fun t => n fun q m => Classical.byContradiction fun u => t ⟨q,m,u⟩
  obtain ⟨p,m,u⟩ := f
  have v : χ p * W p = -1 := by rcases k.sign p with i|i <;> rcases h.sign p with j|j <;> grind
  have r := translate nd m (fun q => χ q * W q)
  have t (q : V → Bool) : χ (shift p q) * W (shift p q) = (-1) * (χ q * W q) := by
    rw [h.linear,k.linear,← v]
    ac_rfl
  simp only [t,SignedSum.factor] at r
  omega

end Xinghan.Joint.Alternating
