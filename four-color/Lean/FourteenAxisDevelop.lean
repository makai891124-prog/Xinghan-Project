import FourteenPiecesResult

/-! 空面也保留三条边。局部转向允许为零时仍能把方向同时对齐。 -/

namespace Xinghan.Joint.Axis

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
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}
open Xinghan.Joint.RimSignal
variable {r t : Int}
open Xinghan.Joint.Winding
open Xinghan.Joint.TripleField
open Xinghan.Joint.Clusters (part)
variable {A B C : V → V → V → Prop} {θ : V → V → V → Int}
open Xinghan.Joint.Pieces
variable {e f : Edge V}

def ternary (U : V → V → Int) := ∀ x y, U x y % 3 = U x y

theorem piece_frame (m : Completion.scene G s v Y fs) (a : piece Y fs A σ) :
    ∃ U, reads fs U σ := by
  have t (x : V) := (criterion m x 3 (σ x)).mpr (fun n =>
    Int.dvd_iff_emod_eq_zero.mpr (a.close _ n))
  let U x := Classical.choose (t x)
  refine ⟨U,?_⟩
  intro x y z q
  have k : 3 ∣ σ x y z - gradient (U x) y z :=
    Classical.choose_spec (t x) _ _ (mem_table.mpr q)
  rw [Int.dvd_iff_emod_eq_zero] at k
  unfold gradient at k
  unfold turn
  omega

theorem match_piece (a : piece Y fs A σ) (t : reads fs U σ) :
    flat fs 3 (mismatch U) := by
  intro x y z f
  have p := t _ _ _ f
  have q := t _ _ _ (rotate f)
  have r := t _ _ _ (rotate (rotate f))
  rw [← a.agree _ _ _ (rotate f)] at r
  rw [a.agree _ _ _ f] at p
  unfold mismatch
  rw [Int.dvd_iff_emod_eq_zero]
  unfold turn at p q r
  omega

theorem develop (m : Completion.scene G s v Y fs) (a : piece Y fs A σ) :
    ∃ U, ternary U ∧ aligned (cut G v) U ∧ reads fs U σ := by
  obtain ⟨W,u⟩ := piece_frame m a
  have b : skew (cut G v) 3 (mismatch W) := by
    intro x y _
    unfold mismatch
    rw [Int.dvd_iff_emod_eq_zero]
    omega
  obtain ⟨p,t⟩ := on_disk m 3 _ b (match_piece a u)
  refine ⟨adjust W p,?_,?_,?_⟩
  · intro x y
    unfold adjust
    omega
  · intro x y e
    have h := Int.dvd_iff_emod_eq_zero.mp (t _ _ e)
    unfold mismatch at h
    unfold adjust
    omega
  intro x y z f
  rw [unchanged,u _ _ _ f]

end Xinghan.Joint.Axis
