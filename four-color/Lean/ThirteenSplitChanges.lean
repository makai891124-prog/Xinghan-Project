import ThirteenSwapTransfer

/-!
# 外层、目标与内层的三个不同自由位

内外两个改变都带有一条根路和一对 C→B 的读数。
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


theorem Setup.changed_ac (P : Setup G v x l f c)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (hit : Two (P.start σ) (f A) (f C) u) (miss : ¬ Two (P.start τ) (f A) (f C) u) :
    ∃ j ∈ P.bc, P.owner u = some j ∧ σ j ≠ τ j ∧ P.start σ u = f C ∧ P.start τ u = f B := by
  have ne : P.start σ u ≠ P.start τ u := fun eq => miss (by unfold Two; rw [← eq]; exact hit)
  cases h : tag (cut G v).edge (lanePin x l) c u with
  | none => exact (ne (P.locked h)).elim
  | some j =>
    have diff := mt (P.bit_eq h).mpr ne
    have mj : j ∈ P.bc := byContradiction fun k => diff ((same _ k).trans (same' _ k).symm)
    have own : P.owner u = some j := by
      simp [Setup.owner,P.bc_member mj ((tag_mem_iff j u).mp h),h]
    have old := (P.start_inside own σ).resolve_left fun e => by
      rcases hit with t|t <;> exact nomatch P.chart.separate (e.symm.trans t)
    exact ⟨j,mj,own,diff,old,(P.start_inside own τ).resolve_right (fun h => miss (.inr h))⟩

def Setup.splitChanges (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (i : K G v x l c) :=
  ∃ j ∈ P.bc, ∃ k ∈ P.bc, ∃ u w,
    j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ σ j ≠ τ j ∧ σ k ≠ τ k ∧
    P.owner u = some j ∧ P.ext i u ∧ P.owner w = some k ∧ ¬ P.ext i w ∧
    P.along σ i p u ∧ Link (cut G v).edge (P.start (toggleAt i σ)) (f A) (f C) (x s) w ∧
    P.start σ u = f C ∧ P.start τ u = f B ∧ P.start σ w = f C ∧ P.start τ w = f B

theorem Setup.swapped_changes (P : Setup G v x l f c)
    (hs : P.live σ) (hs' : P.live (toggleAt i σ)) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (h : P.swapped fs σ τ i a b) (nz : P.outerSum fs σ i ≠ 0) :
    P.splitChanges σ τ i := by
  obtain ⟨u,path,out⟩ := P.swapped_outside ht h
  obtain ⟨w,inside,trail,miss⟩ := P.swapped_inside hs hs' ht surface links same same' diff h nz
  have mi : i ∈ P.bc := byContradiction fun n => diff ((same i n).trans (same' i n).symm)
  have fr : Frozen P.bc ρ (toggleAt i σ) :=
    fun j n => (ReturnOrder.set_off _ _ (fun eq : j = i => n (eq.symm ▸ mi))).trans (same j n)
  obtain ⟨j,mj,ju,dj,cj,bj⟩ := P.changed_ac same same' (Walk.ends path).2 out
  obtain ⟨k,mk,kw,dk,ck,bk⟩ := P.changed_ac fr same' trail.ends miss
  have ext := (Walk.ends path).1
  have ji : j ≠ i := by rintro rfl; exact P.ext_out ext ju
  have ki : k ≠ i := by
    rintro rfl
    exact dk ((Bool.eq_not_of_ne (Ne.symm (P.toggle_diff k σ))).trans
      (Bool.eq_not_of_ne (Ne.symm diff)).symm)
  have jk : j ≠ k := by
    rintro rfl
    exact inside (P.ext_tag ext (P.owner_tag ju).2 (P.owner_tag kw).2)
  have eq : toggleAt i σ k = σ k := ReturnOrder.set_off _ _ ki
  exact ⟨j,mj,k,mk,u,w,ji,ki,jk,dj,eq ▸ dk,ju,ext,kw,inside,path,trail,cj,bj,
    ((P.bit_eq (P.owner_tag kw).2).mpr eq.symm).trans ck,bk⟩

end Xinghan.Joint
