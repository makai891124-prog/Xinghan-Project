import ThirteenFiveLevels

/-!
# 一个起点上的标定，适用于所有相反行

只使用初色、半程分组、根区与根区内半程颜色。
不需要先选另一份实现，更不需要知道路径怎样合并。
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

noncomputable def chartHeight (mid root blue dark : Prop) : Int :=
  if root then (if blue ↔ ¬ dark then 0 else 5)
  else if mid then (if blue then 1 else 4)
  else if blue then 3 else 2

noncomputable def Setup.heightAt (P : Setup G v x l f c)
    (σ : Bits G v x l c) (y : V) :=
  chartHeight (mask (P.half σ) y = (f B).1)
    (runHit G v x f (P.start σ) 4 y) (P.start σ y = f B) (P.half σ y = f D)

theorem Setup.five_d (P : Setup G v x l f c) (hs : P.live σ) (m : y ∈ l) :
    stamp (P.history σ y) 5 ↔ P.half σ y = f D := by
  rw [← P.five_color_at hs m]
  exact ⟨congrArg f,fun e => P.chart.separate e⟩

theorem Setup.eight_b (P : Setup G v x l f c)
    (hs : P.live σ) (go : P.out σ i ≠ σ i) (my : P.owner y = some i) :
    stamp (P.history σ y) 8 ↔ P.start σ y = f B := by
  have m := P.owned_member my
  have eq : f (P.history σ y 0) = P.start σ y := P.history_ink hs 0 (by decide) _
  rw [← seam_bit (P.open_time hs m) (P.seam_ends hs my go m),← eq]
  exact ⟨congrArg f,fun e => P.chart.separate e⟩

theorem Setup.peak_character (P : Setup G v x l f c) (hs : P.live σ) (m : y ∈ l) :
    peakAt (stamp (P.history σ y)) ↔
      runHit G v x f (P.start σ) 4 y ∧
        (stamp (P.history σ y) 8 ↔ ¬ stamp (P.history σ y) 5) := by
  have h := P.quiet_four hs m
  have g := (P.open_time hs m).gap 2 (by decide)
  change stamp (P.history σ y) 2 →
    ¬ stamp (P.history σ y) 3 ∧ ¬ stamp (P.history σ y) 4 at g
  unfold quietAt winPulse at h
  unfold peakAt
  grind only

theorem Setup.band_is_height (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (my : P.owner y = some i) : P.bandAt σ τ y = P.heightAt σ y := by
  have m := P.owned_member my
  have tag := P.paired_eight ht hs go' go (Ne.symm diff) my m
  have k := P.half_hit hs ht m
  have locked (hit : runHit G v x f (P.start σ) 4 y) :
      stamp (P.history σ y) 5 ↔ stamp (P.history τ y) 5 := by
    rw [stamp,P.hit_static_five hs ht m hit]
    rfl
  have blue := P.eight_b hs go my
  have dark := P.five_d hs m
  unfold Setup.heightAt Setup.bandAt band chartHeight
  rw [P.peak_character hs m,P.peak_character ht m,← k,← blue,← dark,P.fifth_bc hs m,tag]
  unfold dimAt
  by_cases hit : runHit G v x f (P.start σ) 4 y
  · rw [← locked hit]
    grind only
  simp [hit]

theorem Setup.height_one_bit (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (my : P.owner y = some i) :
    P.heightAt τ y = if σ i = τ i then P.heightAt σ y else 5 - P.heightAt σ y := by
  have m := P.owned_member my
  have locked (hit : runHit G v x f (P.start σ) 4 y) : P.half σ y = P.half τ y := by
    rw [← P.five_color_at hs m,← P.five_color_at ht m,P.hit_static_five hs ht m hit]
  have s := P.start_inside my σ
  have t := P.start_inside my τ
  have tag := P.bit_eq (σ := σ) (τ := τ) (P.owner_tag my).2
  have bc : f B ≠ f C := fun k => nomatch P.chart.separate k
  unfold Setup.heightAt
  rw [← P.half_mask hs ht,← P.half_hit hs ht m]
  unfold chartHeight
  by_cases h : runHit G v x f (P.start σ) 4 y
  · rw [← locked h]
    grind only
  grind only

end Xinghan.Joint
