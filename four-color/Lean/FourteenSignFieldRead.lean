import FourteenFanFieldResult

/-! 一张有向三角面只留一个正负号。内点模三平衡，边界先不设限。 -/

namespace Xinghan.Joint.SignField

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

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
variable {p q : V → Int}

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}

noncomputable def charge (fs : List (Face V)) (σ : V → V → V → Int) (x : V) :=
  total (linkTable fs x) (σ x) % 3

structure balanced (Y : Seat → V) (fs : List (Face V)) (σ : V → V → V → Int) : Prop where
  sign : ∀ x y z, CyclicFace fs x y z → σ x y z = 1 ∨ σ x y z = -1
  agree : ∀ x y z, CyclicFace fs x y z → σ x y z = σ y z x
  close : ∀ x, internal Y x → charge fs σ x = 0

def reads (fs : List (Face V)) (U : V → V → Int) (σ : V → V → V → Int) :=
  ∀ x y z, CyclicFace fs x y z → turn U x y z = σ x y z % 3

theorem measured (r : reads fs U σ) (x : V) :
    charge fs σ x = total (linkTable fs x) (gradient (U x)) % 3 := by
  have k : 3 ∣ total (linkTable fs x) (fun a b => σ x a b - gradient (U x) a b) := by
    apply total_dvd
    intro a b e
    have u := r _ _ _ (mem_table.mp e)
    simp only [gradient,Int.dvd_iff_emod_eq_zero]
    unfold turn at u
    omega
  rw [total_sub,Int.dvd_iff_emod_eq_zero] at k
  unfold charge
  omega

theorem frames (m : Completion.scene G s v Y fs) (h : balanced Y fs σ) :
    ∃ U, local_frames fs U ∧ reads fs U σ := by
  have f (x : V) := (criterion m x 3 (σ x)).mpr (fun n =>
    Int.dvd_iff_emod_eq_zero.mpr (h.close x n))
  let U x := Classical.choose (f x)
  have r : reads fs U σ := by
    intro x y z t
    have k : 3 ∣ σ x y z - gradient (U x) y z :=
      Classical.choose_spec (f x) _ _ (mem_table.mpr t)
    rw [Int.dvd_iff_emod_eq_zero] at k
    unfold gradient at k
    unfold turn
    omega
  refine ⟨U,⟨?_,?_⟩,r⟩
  · intro x y z t
    rw [r _ _ _ t]
    have := h.sign _ _ _ t
    omega
  intro x y z t
  rw [r _ _ _ t,r _ _ _ (rotate t),h.agree _ _ _ t]

end Xinghan.Joint.SignField
