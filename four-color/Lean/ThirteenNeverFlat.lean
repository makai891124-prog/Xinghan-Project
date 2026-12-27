import ThirteenLowExact

/-!
# 被根在时刻四命中的点不能有两种时刻五记录

一行的空窗口和另一行的双端 D 窗口若在同一个顶点重叠，
那一点在半程已由 r 钉住，却必须同时是 D 和非 D。这排除了 flatTimes。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface Integrates)
open Xinghan.Ten (stamp Time Edge)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}


theorem Setup.pulse_five (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (m : y ∈ l)
    (pulse : winPulse (stamp (P.history σ y) 2) (stamp (P.history σ y) 3)
      (stamp (P.history σ y) 4) (stamp (P.history σ y) 5)) :
    P.history σ y 5 = P.history τ y 5 := by
  have hit : runHit G v x f (P.start σ) 4 y :=
    not_not.mp (mt (P.quiet_four hs m).mpr (not_not.mpr pulse))
  exact P.hit_static_five hs ht m hit

theorem Setup.no_flat_times (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ) (m : y ∈ l) :
    ¬ flatTimes (P.history σ y) (P.history τ y) := by
  rintro (⟨_,a,b,d,e,_,g⟩|⟨_,a,b,d,e,_,g⟩)
  · exact e ((P.pulse_five hs ht m ⟨b,d,iff_of_false a e⟩).trans g)
  exact e ((P.pulse_five ht hs m ⟨b,d,iff_of_false a e⟩).trans g)

theorem Setup.never_flat (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ) (i) : ¬ P.flatHere σ τ i := by
  rintro ⟨y,own,bad⟩
  have m : y ∈ l := by
    apply byContradiction
    intro out
    have n := tag_pin (cut G v).edge c (show lanePin x l y from .inl out)
    exact nomatch n.symm.trans (P.owner_tag own).2
  exact P.no_flat_times hs ht m bad

theorem Setup.paired_eight (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (my : P.owner y = some i) (m : y ∈ l) :
    stamp (P.history σ y) 8 ↔ ¬ stamp (P.history τ y) 8 := by
  have neq : P.start σ y ≠ P.start τ y := mt (P.bit_eq (P.owner_tag my).2).mp diff
  have ne : P.history σ y 0 ≠ P.history τ y 0 := by
    intro eq
    exact neq ((P.history_ink hs 0 (by decide) y).symm.trans
      ((congrArg f eq).trans (P.history_ink ht 0 (by decide) y)))
  have s := P.seam_ends hs my go m
  have t := P.seam_ends ht my go' m
  rw [← seam_bit (P.open_time hs m) s,← seam_bit (P.open_time ht m) t]
  grind only

theorem Setup.low_five_same (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (ab : P.collar i a b) (a0 : stamp (P.history σ a) 0) (t0 : stamp (P.history τ a) 0)
    (lo : ¬ dimAt (stamp (P.history σ a))) :
    stamp (P.history σ a) 5 ↔ stamp (P.history τ a) 5 := by
  have m := (P.finite.2 _ _ ab.2.2.1).1
  have e : hinge (stamp (P.history σ a)) ↔ hinge (stamp (P.history τ a)) := by
    rw [← P.hinge_iff hs m,← P.hinge_iff ht m,P.equal_H hs ht m]
  have lt := mt (P.same_dim hs ht m).mpr lo
  have s : ¬ stamp (P.history σ a) 2 := ((P.collar_clock hs ab).sparse 0 a0).2
  have t : ¬ stamp (P.history τ a) 2 := ((P.collar_clock ht ab).sparse 0 t0).2
  unfold dimAt at lo lt
  unfold hinge at e
  grind only

end Xinghan.Joint
