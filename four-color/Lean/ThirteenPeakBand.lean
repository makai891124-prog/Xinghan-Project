import ThirteenPeakStep

/-!
# 两行峰值之间的六层

0 与 5 是两份记录各自的峰值，1 与 4 是半程 BC，2 与 3 在半程 AD，
后两对各按初色分开。每条内部边至多跨一级。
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

noncomputable def band (s t m e : Prop) : Int :=
  if s then 0 else if t then 5 else if m then (if e then 1 else 4) else if e then 3 else 2

theorem band_edge {s t m e u v n f : Prop}
    (st : s → ¬ t)
    (ms : m → ¬ s) (mt : m → ¬ t)
    (mn : m → ¬ n) (ef : e ↔ ¬ f)
    (su : s → u ∨ (n ∧ f)) (us : u → s ∨ (m ∧ e))
    (tv : t → v ∨ (n ∧ ¬ f)) (vt : v → t ∨ (m ∧ ¬ e)) :
    (band s t m e - band u v n f).natAbs ≤ 1 := by
  unfold band
  by_cases h : s <;> by_cases k : t <;> by_cases l : m <;> grind only

noncomputable def Setup.bandAt (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (u : V) :=
  band (peakAt (stamp (P.history σ u))) (peakAt (stamp (P.history τ u)))
    (dimAt (stamp (P.history σ u))) (stamp (P.history σ u) 8)

theorem Setup.band_step (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (my : P.owner y = some i) (mz : P.owner z = some i) (yz : (cut G v).edge y z) :
    (P.bandAt σ τ y - P.bandAt σ τ z).natAbs ≤ 1 := by
  obtain ⟨ly,lz⟩ := P.finite.2 _ _ yz
  have oy := P.open_time hs ly
  have oz := P.open_time hs lz
  have alt {u} (mu : P.owner u = some i) (m : u ∈ l) :
      stamp (P.history τ u) 8 ↔ ¬ stamp (P.history σ u) 8 :=
    P.paired_eight ht hs go' go (Ne.symm diff) mu m
  have zy := (cut G v).symm yz
  apply band_edge (P.peaks_apart hs ht go go' diff my)
    (no_high_peak oy) (fun h => no_high_peak (P.open_time ht ly) ((P.same_dim hs ht ly).mp h))
    (seam_dim_exclusive oy oz (P.seam_ends hs my go ly) (P.seam_ends hs mz go lz) (P.time_ne hs yz))
    (P.neighbor_eight hs go my mz yz) (P.near_peak hs go my mz yz) (P.near_peak hs go mz my zy)
  · intro h
    rw [P.same_dim hs ht lz,← alt mz lz]
    exact P.near_peak ht go' my mz yz h
  · intro h
    rw [P.same_dim hs ht ly,← alt my ly]
    exact P.near_peak ht go' mz my zy h

theorem Setup.band_reverse (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (my : P.owner y = some i) :
    P.bandAt σ τ y + P.bandAt τ σ y = 5 := by
  have m := P.owned_member my
  have k := P.peaks_apart hs ht go go' diff my
  unfold Setup.bandAt band
  rw [← P.same_dim hs ht m,P.paired_eight ht hs go' go (Ne.symm diff) my m]
  grind only

end Xinghan.Joint
