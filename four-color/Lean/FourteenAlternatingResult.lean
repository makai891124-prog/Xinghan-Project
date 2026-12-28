import FourteenAlternatingZero

/-! 不区分核的读数必可表示成配对。因而一条全核同值边有一个可用于换元的实际见证。 -/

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


def realizes (s : List V) (D : List (Edge V)) (p : V → Bool) (χ : (V → Bool) → Int) :=
  ∀ q ∈ switchCube s, form D p q = χ q

theorem image (a : inside s D) (nd : s.Nodup) (h : character χ) :
    Probes.silent s D χ ↔ ∃ p ∈ switchCube s, realizes s D p χ := by
  constructor
  · intro r
    apply Classical.byContradiction
    intro n
    have t : acc (switchCube s) (fun p => acc (switchCube s) (fun q => form D p q * χ q)) = 0 := by
      apply SignedSum.zero
      intro p m
      exact match_zero nd (char D p) χ h (fun w => n ⟨p,m,w⟩)
    have k (q : V → Bool) : acc (switchCube s) (fun p => form D p q * χ q) =
        2 ^ s.length * (χ q * mark (kernel D q)) := by
      have f (p) : form D p q * χ q = χ q * form D q p := by rw [exchanged,Int.mul_comm]
      simp only [f,SignedSum.factor,scalar a nd]
      ac_rfl
    rw [exchange] at t
    simp only [k,SignedSum.factor] at t
    rw [Probes.eliminate nd h,show mark (Probes.silent s D χ) = 1 by simp [mark,r],Int.mul_one] at t
    have b := Int.mul_pos (show 0 < (2:Int) ^ s.length from Int.pow_pos (by decide)) (exists_zero s D)
    omega
  rintro ⟨p,m,k⟩ q u w
  rw [← k q u,exchanged]
  exact (iff_kernel a nd q).mp w p m

theorem response (a : inside s D) (nd : s.Nodup) (h : tied D x y) :
    ∃ p ∈ switchCube s, p x = p y ∧ realizes s D p (PairReading.read x y) := by
  have r : Probes.silent s D (PairReading.read x y) :=
    (PairReading.same s D).mpr fun p _ => h p
  obtain ⟨p,m,k⟩ := (image a nd (PairReading.char x y)).mp r
  have b := k p m
  rw [both] at b
  exact ⟨p,m,by unfold PairReading.read at b; split at b <;> simp_all,k⟩

end Xinghan.Joint.Alternating
