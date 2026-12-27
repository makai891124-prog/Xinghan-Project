import ThirteenRawTwelve

/-!
# 两行的峰值不相交。离开其中一层只能经由指定初色的半程 BC 点。

这里对 i 的每条内部边证明，没有假定它位于某条特殊路径。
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


open Xinghan.Ten (Face)

theorem Setup.owned_member (P : Setup G v x l f c) (my : P.owner y = some i) : y ∈ l := by
  apply byContradiction
  intro out
  have n := tag_pin (cut G v).edge c (show lanePin x l y from .inl out)
  exact nomatch n.symm.trans (P.owner_tag my).2

theorem Setup.neighbor_eight (P : Setup G v x l f c)
    (hs : P.live σ) (go : P.out σ i ≠ σ i)
    (my : P.owner y = some i) (mz : P.owner z = some i)
    (yz : (cut G v).edge y z) :
    stamp (P.history σ y) 8 ↔ ¬ stamp (P.history σ z) 8 := by
  obtain ⟨ly,lz⟩ := P.finite.2 _ _ yz
  have sy := P.seam_ends hs my go ly
  have sz := P.seam_ends hs mz go lz
  have := P.time_ne hs yz 0
  rw [← seam_bit (P.open_time hs ly) sy,← seam_bit (P.open_time hs lz) sz]
  grind only

theorem Setup.peaks_apart (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (my : P.owner y = some i)
    (hy : peakAt (stamp (P.history σ y))) : ¬ peakAt (stamp (P.history τ y)) := by
  have m := P.owned_member my
  have eq := P.paired_eight hs ht go go' diff my m
  have h := P.no_flat_times hs ht m
  have n := seam_bit (P.open_time hs m) (P.seam_ends hs my go m)
  have p := seam_bit (P.open_time ht m) (P.seam_ends ht my go' m)
  unfold flatTimes at h
  unfold peakAt at hy ⊢
  grind only

theorem Setup.near_peak (P : Setup G v x l f c)
    (hs : P.live σ) (go : P.out σ i ≠ σ i)
    (my : P.owner y = some i) (mz : P.owner z = some i)
    (yz : (cut G v).edge y z)
    (hy : peakAt (stamp (P.history σ y))) :
    peakAt (stamp (P.history σ z)) ∨
      (dimAt (stamp (P.history σ z)) ∧ stamp (P.history σ z) 8) := by
  obtain ⟨ly,lz⟩ := P.finite.2 _ _ yz
  have sy := P.seam_ends hs my go ly
  have sz := P.seam_ends hs mz go lz
  have oy := P.open_time hs ly
  have oz := P.open_time hs lz
  have ne := P.time_ne hs yz
  have q := P.neighbor_eight hs go my mz yz
  rcases hy with ⟨y8,y2,y3,y4,y5⟩|⟨y8,y2,y5⟩
  · have z8 := q.mp y8
    have ⟨z0,z9⟩ := sz.resolve_left (fun m => z8 m.2)
    have pair := flat_step_clock oy oz ne ((seam_bit oy sy).mpr y8) y8 z0 z9 y2 y3 y4 y5
    exact .inl (.inr ⟨z8,pair⟩)
  have z8 := not_not.mp (mt q.mpr y8)
  by_cases k : dimAt (stamp (P.history σ z))
  · exact .inr ⟨k,z8⟩
  have z2 : ¬ stamp (P.history σ z) 2 := fun t => ne 2 (Eq.trans y2 (Eq.symm t))
  have z5 : ¬ stamp (P.history σ z) 5 := fun t => ne 5 (Eq.trans y5 (Eq.symm t))
  exact .inl (.inl ⟨z8,z2,(not_or.mp k).1,(not_or.mp k).2,z5⟩)

theorem no_high_peak {r : Time → Ink} (o : OpenTime r) (m : dimAt (stamp r)) :
    ¬ peakAt (stamp r) := by
  rintro (⟨_,_,a,b,_⟩|⟨_,a,_⟩)
  · exact not_or.mpr ⟨a,b⟩ m
  exact not_or.mpr (o.gap 2 (by decide) a) m

end Xinghan.Joint
