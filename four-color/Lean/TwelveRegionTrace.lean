import TwelveRegionShift

/-!
# 输出的非 BC 方向也相同时，原三点链继续截断半程 BD 路

两份记录中第八层点若在时刻五仍为 B，其第 5 至第 7 刻都不能出现 D。
邻边第三点此时的 AC 根可由半程分组和第七刻的 D 读数复原。
-/
namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Shadow.Seat
open Xinghan.Kempe (Walk Link Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b y z u w : V}
  {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.ReturnOrder (Frozen)
variable {ρ : Bits G v x l c}

theorem Setup.root_trace (P : Setup G v x l f c) (hs : P.live σ)
    (uz : (cut G v).edge u z) (wu : (cut G v).edge w u)
    (z4 : stamp (P.history σ z) 4) (z89 : stamp (P.history σ z) 8 ∨ stamp (P.history σ z) 9)
    (w5 : stamp (P.history σ w) 5) :
    runHit G v x f (P.half σ) 0 u ↔
      (dimAt (stamp (P.history σ u)) ↔ ¬ stamp (P.history σ u) 7) := by
  obtain ⟨mu,mz⟩ := P.finite.2 _ _ uz
  have oz := P.open_time hs mz
  have ou := P.open_time hs mu
  have u4 : ¬ stamp (P.history σ u) 4 := fun h => P.hist_ne hs uz 4 (Eq.trans h (Eq.symm z4))
  have u5 : ¬ stamp (P.history σ u) 5 := fun h => P.hist_ne hs wu 5 (Eq.trans w5 (Eq.symm h))
  have u6 : stamp (P.history σ u) 6 ↔ ¬ stamp (P.history σ u) 7 := by
    have z5 : ¬ stamp (P.history σ z) 5 := (oz.gap 4 (by decide) z4).1
    have z6 : ¬ stamp (P.history σ z) 6 := (oz.gap 4 (by decide) z4).2
    have z7 : ¬ stamp (P.history σ z) 7 := fun h =>
      z89.elim (oz.gap 7 (by decide) h).1 (oz.gap 7 (by decide) h).2
    have cover := open_cover ou oz (P.time_ne hs uz) 5 (by decide)
    change (stamp (P.history σ u) 5 ∨ stamp (P.history σ u) 6 ∨ stamp (P.history σ u) 7) ∨
      stamp (P.history σ z) 5 ∨ stamp (P.history σ z) 6 ∨ stamp (P.history σ z) 7 at cover
    exact ⟨fun h => (ou.gap 6 (by decide) h).1,fun _ => by grind only⟩
  have pulse : pulseAt (P.history σ u) 5 ↔ winPulse (stamp (P.history σ u) 3)
      (stamp (P.history σ u) 4) (stamp (P.history σ u) 5) (stamp (P.history σ u) 6) :=
    window_pulse ou 3 (by decide)
  rw [← P.mid_pulse hs,pulse]
  simp [winPulse,dimAt,u4,u5,u6]

theorem Setup.trace_preserved (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (last : Frozen P.bc (P.out σ) (P.out τ))
    (ad : mask c u ≠ (f B).1) (m : u ∈ l) :
    stamp (P.history σ u) 7 ↔ stamp (P.history τ u) 7 := by
  have old := P.frozen_ad same same' ad
  have newer : P.last σ u = P.last τ u := by
    rw [← P.out_exact hs,← P.out_exact ht]
    exact P.frozen_ad (fun _ _ => rfl) last ad
  have o := P.ad_stay_all hs ad m
  have n := P.ad_stay_all ht ad m
  rw [newer,old,P.last_hit hs ht m,n,P.initial_d hs,old,P.initial_d ht] at o
  grind only

end Xinghan.Joint
