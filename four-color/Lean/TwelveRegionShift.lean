import TwelveRegionSwap
import TwelveChange

/-!
# 7–8–9 三点链在相反初始方向下的两种结果

固定非 BC 位。若在半程变为 6–5–4，则原 7–8 边旁所有第三点都变为同侧。
原有的异侧第三点被迫改变末态，因而至少有一个非 BC 输出位不同。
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

theorem Setup.shift_aligned (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (my : P.owner y = some i) (mz : P.owner z = some i)
    (h7 : P.coilLevel σ y = 7) (h8 : P.coilLevel σ z = 8)
    (h6 : P.coilLevel τ y = 6) (h5 : P.coilLevel τ z = 5)
    (uy : (cut G v).edge u y) (yz : (cut G v).edge y z) (zu : (cut G v).edge z u) :
    P.alignedAt τ u := by
  have ad : mask c u ≠ (f B).1 := fun h => P.not_three_owners uy yz zu
    (P.owners_along my ((cut G v).symm uy) h) my mz
  have new := (P.phase_face ht go' my mz uy yz zu).1 (.inl (.inr ⟨h6,h5⟩))
  obtain ⟨mu,ly⟩ := P.finite.2 _ _ uy
  have lz := (P.finite.2 _ _ zu).1
  have trace := (P.trace_same hs ht mu ly lz).mpr new.1
  have eq : stamp (P.history σ u) 0 ↔ dimAt (stamp (P.history σ u)) := by
    apply byContradiction
    intro n
    have phase := (P.phase_face hs go my mz uy yz zu).2 trace n
    unfold gatePhase crossPhase at phase
    omega
  have first : stamp (P.history τ u) 0 ↔ stamp (P.history σ u) 0 := by
    rw [P.initial_d hs,P.initial_d ht,P.frozen_ad same same' ad]
  exact first.trans (eq.trans ((P.same_dim hs ht mu).trans new.2.1.symm))

theorem Setup.shift_output (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (ad : mask c u ≠ (f B).1) (m : u ∈ l)
    (old : ¬ P.alignedAt σ u) (new : P.alignedAt τ u) :
    ∃ k, k ∉ P.bc ∧ tag (cut G v).edge (lanePin x l) c u = some k ∧ P.out σ k ≠ P.out τ k := by
  have diff : P.last σ u ≠ P.last τ u := by
    intro eq
    have o := P.ad_stay_all hs ad m
    have n := P.ad_stay_all ht ad m
    rw [eq,P.frozen_ad same same' ad,P.last_hit hs ht m, n] at o
    change ((P.alignedAt τ u ↔ _) ↔ (P.alignedAt σ u ↔ _)) at o
    grind only
  rw [← P.out_exact hs,← P.out_exact ht] at diff
  cases mark : tag (cut G v).edge (lanePin x l) c u with
  | none => exact (diff (P.locked mark)).elim
  | some k => exact ⟨k,(P.ad_key ad mark).1,rfl,mt (P.bit_eq mark).mpr diff⟩

theorem Setup.swap_or_output (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (zy : P.innerStep fs σ i z y) (zw : P.innerStep fs σ i z w)
    (hy : P.coilLevel σ y = 7) (hz : P.coilLevel σ z = 8) (hw : P.coilLevel σ w = 9) :
    P.coilLevel τ w = 4 ∧
    ((P.coilLevel τ y = 2 ∧ P.coilLevel τ z = 3) ∨
      (P.coilLevel τ y = 6 ∧ P.coilLevel τ z = 5 ∧ ¬ P.innerStep fs τ i z y ∧
        ∃ k, k ∉ P.bc ∧ P.out σ k ≠ P.out τ k)) := by
  obtain ⟨_,h4,alt⟩ := P.swap_seven_nine hs ht surface go go' diff zy zw hy hz hw
  refine ⟨h4,?_⟩
  rcases alt with ⟨_,_,h⟩|⟨_,_,h6,h5⟩
  · exact .inl h
  obtain ⟨u,off,ou,uy,yz,zu⟩ := P.inner_triangle surface (P.step_back zy)
  have ad : mask c u ≠ (f B).1 := fun h => ou (P.owners_along zy.1 zu h)
  have on' := P.shift_aligned hs ht go go' same same' zy.2.1 zy.1 hy hz h6 h5 uy yz zu
  obtain ⟨k,m,_,ne⟩ := P.shift_output hs ht same same' ad (P.finite.2 _ _ uy).1 off on'
  refine .inr ⟨h6,h5,?_,k,m,ne⟩
  intro e
  obtain ⟨b,contr,_,by',_,zb⟩ := P.inner_triangle surface (P.step_back e)
  exact contr (P.shift_aligned hs ht go go' same same' zy.2.1 zy.1 hy hz h6 h5 by' yz zb)

end Xinghan.Joint
