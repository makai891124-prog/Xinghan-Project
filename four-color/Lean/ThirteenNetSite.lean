import ThirteenPeakBand

/-!
# 净量的实际见证

选出的三角面不触及任一行入口。非零的符号决定未校正读数取 +4 还是 −4。
来自同一行的全部非入口见证都在同一端层。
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

theorem Setup.peak_front (P : Setup G v x l f c)
    (hs : P.live σ) (go : P.out σ i ≠ σ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) (h : P.highPart σ y a b ≠ 0) :
    peakAt (stamp (P.history σ y)) ∧ ¬ P.port σ a ∧ ¬ P.port σ b := by
  have k := not_or.mp (mt (P.high_front hs go ab my ya by' a0).2 h)
  refine ⟨?_,k⟩
  unfold Setup.highPart at h
  split at h
  next hi =>
    exact ((P.opp_allow hs go ab my ya by' a0).resolve_left h |>.resolve_right
      (fun t => t.1 hi.1)).2.2
  exact (h rfl).elim

theorem Setup.high_peak (P : Setup G v x l f c)
    (hs : P.live σ) (go : P.out σ i ≠ σ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (h : P.highPart σ y a b ≠ 0) :
    peakAt (stamp (P.history σ y)) ∧ ¬ P.port σ a ∧ ¬ P.port σ b := by
  rcases Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
    (P.collar_avoid hs (P.collar_symm ab)) with a0|b0
  · exact P.peak_front hs go ab my ya by' a0 h
  obtain ⟨m,n,p⟩ := P.peak_front hs go (P.collar_symm ab) my
    ((cut G v).symm by') ((cut G v).symm ya) b0 (by rw [P.high_skew hs ab]; omega)
  exact ⟨m,p,n⟩

def Setup.netSite (P : Setup G v x l f c) (fs : List (Face V))
    (σ τ : Bits G v x l c) (i : K G v x l c) (y a b : V) : Prop :=
  (y,a,b) ∈ fs.flatMap (P.tips i) ∧ P.shareAt σ τ false y a b ≠ 0

theorem Setup.site_info (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (site : P.netSite fs σ τ i y a b) :
    P.owner y = some i ∧ P.bandAt σ τ y = 5 ∧ peakAt (stamp (P.history τ y)) ∧
    ¬ P.eitherPort σ τ a ∧ ¬ P.eitherPort σ τ b ∧ ¬ P.sharedAD σ τ a ∧
    P.slotRead σ τ false y a b = 2 * P.shareAt σ τ false y a b ∧
    (P.slotRead σ τ false y a b).natAbs = 4 ∧
    P.slotRead σ τ true y a b = P.shareAt σ τ false y a b := by
  obtain ⟨_,my,ya,by',ab⟩ := P.tip_spec surface site.1
  have k := site.2
  have no : ¬ (P.port σ a ∨ P.port σ b) := by
    intro h
    simp [Setup.shareAt,h] at k
  have eq : P.shareAt σ τ false y a b = P.highPart τ y a b := by simp [Setup.shareAt,no]
  have peak := P.high_peak ht go' ab my ya by' (by rw [← eq]; exact k)
  have absent := P.peaks_apart ht hs go' go (Ne.symm diff) my peak.1
  have five : P.bandAt σ τ y = 5 := by simp [Setup.bandAt,band,peak.1,absent]
  have notS : P.highPart σ y a b = 0 := by
    exact byContradiction fun e => absent (P.high_peak hs go ab my ya by' e).1
  obtain ⟨na,nb⟩ := not_or.mp no
  refine ⟨my,five,peak.1,not_or.mpr ⟨na,peak.2.1⟩,not_or.mpr ⟨nb,peak.2.2⟩,?_⟩
  have part := (P.four_part hs ht go go' same same' diff ab my ya by').2 k
  have tick : P.rawTick σ τ 4 true y a b ≠ 0 ∨ P.rawTick σ τ 4 false y a b ≠ 0 := by omega
  have off : ¬ P.sharedAD σ τ a := by
    intro h
    simp [Setup.rawTick,h,unitOf] at tick
  have four : (P.slotRead σ τ false y a b).natAbs = 4 := by
    apply byContradiction
    intro h
    simp [Setup.rawTick,h,unitOf] at tick
  have hh : dimAt (stamp (P.history τ a)) ∧ dimAt (stamp (P.history τ b)) := by
    rw [eq] at k
    unfold Setup.highPart at k
    split at k
    · assumption
    exact (k rfl).elim
  have top := (P.same_dim hs ht (P.finite.2 _ _ ya).2).mpr hh.1
  have side := (P.same_dim hs ht (P.finite.2 _ _ by').1).mpr hh.2
  have raw : P.slotRead σ τ false y a b = 2 * P.shareAt σ τ false y a b := by
    simp [eq,Setup.highPart,top,side,hh,Setup.slotRead] at notS ⊢
    omega
  have one := P.old_unit hs ht go go' same same' diff ab my ya by' off
  have sign := P.same_sign hs ht go go' same same' ab my ya by'
  rw [P.slot_exact hs ht go go' same same' diff ab my ya by',ite_eq_right no] at sign ⊢
  have up := sign true
  have down := sign false
  simp only [orient,ite_true,ite_false,Bool.false_eq_true] at up down
  exact ⟨off,raw,four,by omega⟩

end Xinghan.Joint
