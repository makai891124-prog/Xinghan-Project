import ThirteenActionFive
import ThirteenEighteen

/-!
# 两个外门必须交换根区

当内部两行与各自单翻行都走满，接近外项下界时有且仅有两个
初色 A 的外门。两行能从外侧分别走到这两扇门，次序颠倒。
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


def Setup.swapped (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ τ : Bits G v x l c) (i : K G v x l c) (a b : V) :=
  a ≠ b ∧ P.door fs σ i a ∧ P.door fs σ i b ∧
    P.along σ i p a ∧ P.along σ i s b ∧ P.along τ i p b ∧ P.along τ i s a ∧
    ∀ z, P.door fs σ i z → z = a ∨ z = b

theorem Setup.door_of_frozen (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (door : P.door fs σ i a) : P.door fs τ i a := by
  obtain ⟨out,old,u,g⟩ := door
  exact ⟨out,(P.frozen_ad same same' (P.actual_gate surface g).1).symm.trans old,u,g⟩

theorem Setup.swapped_ports (P : Setup G v x l f c)
    (hs : P.live σ) (hs' : P.live (toggleAt i σ))
    (ht : P.live τ) (ht' : P.live (toggleAt i τ))
    (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (fill : TriangleSpan (cut G v).edge)
    (nz : P.outerSum fs σ i ≠ 0) (nz' : P.outerSum fs τ i ≠ 0)
    (small : (fs.flatMap (P.collarAt i)).length <
      6 * (P.outerSum fs σ i).natAbs + 6 * (P.outerSum fs τ i).natAbs + 6) :
    ∃ a b, P.swapped fs σ τ i a b := by
  have cap := P.outer_reserve hs hs' ht surface go go' same same' diff
  have sm : P.reserves fs σ τ i < 3 := by omega
  obtain ⟨z,u,gz,ez,al,_⟩ := P.outer_signal hs hs' ht ht' surface links go go' same same'
    diff nz nz' sm
  have min' := P.spare_twice_local hs hs' ht ht' surface links go go' diff nz nz'
  have toll := P.outer_account hs hs' ht surface go go' same same' diff
  have forced {a} (door : P.door fs σ i a) : P.reserve σ τ i a := by
    obtain ⟨out,old,v',g⟩ := door
    have a0 : ¬ stamp (P.history σ a) 0 := fun h => by
      exact nomatch P.chart.separate (((P.initial_d hs).mp h).symm.trans old)
    apply byContradiction
    intro n
    have idle : P.idle σ τ i a :=
      ⟨a0,n,al.imp (P.ext_aligned hs surface fill gz g ez out)
        (P.ext_aligned ht surface fill gz g ez out)⟩
    have := (P.flagCount_one (P.idle σ τ i) hs surface g idle).1
    omega
  obtain ⟨a,b,da,db,pa,sb,ne⟩ := P.from_both_local hs hs' surface links nz
  obtain ⟨v',ga⟩ := da.2.2
  obtain ⟨w,gb⟩ := db.2.2
  have only (u) (d : P.door fs σ i u) : u = a ∨ u = b := by
    obtain ⟨t,g⟩ := d.2.2
    exact P.two_limit hs surface (P.reserve σ τ i) sm ga gb
      (forced da) (forced db) ne u t g (forced d)
  obtain ⟨k,r,dk,dr,pk,sr,kr⟩ := P.from_both_local ht ht' surface links nz'
  have rb : r ≠ b := by
    rintro rfl
    have h := (forced db).resolve_left
      (fun e => P.ac_disjoint hs e.1 (P.along_link sb (fun _ _ => rfl)))
    exact P.ac_disjoint ht h.1 (P.along_link sr (fun _ _ => rfl))
  have ra := (only _ (P.door_of_frozen surface same' same dr)).resolve_right rb
  subst r
  have kb := (only _ (P.door_of_frozen surface same' same dk)).resolve_left kr
  subst k
  exact ⟨a,b,ne,da,db,pa,sb,pk,sr,only⟩

theorem Setup.action_opposite (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (act : P.acts σ i b) : ¬ runHit G v x f (P.start τ) 0 b := by
  exact P.action_five hs ht.1 same same' diff act

end Xinghan.Joint
