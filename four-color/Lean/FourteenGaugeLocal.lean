import FourteenGaugePeel

/-! 局部三格标架。每个顶点的零点独立，只在一张面内比较三处转向。 -/

namespace Xinghan.Joint.Gauge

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

open Xinghan.Joint.Eliminate
open Xinghan.Joint.Crossing (skip degree_drop)
open Xinghan.Euler (degreeSum)


def turn (U : V → V → Int) (x y z : V) := (U x z - U x y) % 3

structure local_frames (fs : List (Face V)) (U : V → V → Int) : Prop where
  nonzero : ∀ x y z, CyclicFace fs x y z → turn U x y z ≠ 0
  agree : ∀ x y z, CyclicFace fs x y z → turn U x y z = turn U y z x

theorem rotate (t : CyclicFace fs x y z) : CyclicFace fs y z x :=
  t.elim (fun m => .inr (.inr m)) (fun m => m.elim Or.inl (fun a => .inr (.inl a)))

def mismatch (U : V → V → Int) (x y : V) := U x y - U y x

theorem mismatch_flat (h : local_frames fs U) : flat fs 3 (mismatch U) := by
  intro x y z t
  have p := h.agree _ _ _ t
  have q := h.agree _ _ _ (rotate t)
  unfold mismatch
  rw [Int.dvd_iff_emod_eq_zero]
  unfold turn at p q
  omega

def adjust (U : V → V → Int) (a : V → Int) (x y : V) := (U x y + a x) % 3

theorem unchanged (U : V → V → Int) (a : V → Int) (x y z : V) :
    turn (adjust U a) x y z = turn U x y z := by
  unfold turn adjust
  omega

def aligned (G : Graph V) (W : V → V → Int) :=
  ∀ x y, G.edge x y → W x y = W y x

theorem synchronize (d : exact_table G fs) (h : local_frames fs U) :
    ∃ a, aligned G (adjust U a) ∧ local_frames fs (adjust U a) := by
  have s : skew G 3 (mismatch U) := by
    intro x y _
    unfold mismatch
    rw [Int.dvd_iff_emod_eq_zero]
    omega
  obtain ⟨a,p⟩ := d 3 _ s (mismatch_flat h)
  refine ⟨a,?_,?_,?_⟩
  · intro x y e
    have m := Int.dvd_iff_emod_eq_zero.mp (p _ _ e)
    unfold mismatch at m
    unfold adjust
    omega
  · intro x y z m
    rw [unchanged]
    exact h.nonzero _ _ _ m
  intro x y z m
  rw [unchanged,unchanged]
  exact h.agree _ _ _ m

end Xinghan.Joint.Gauge
