import ThirteenMixEarly

/-!
# 十六项的完整二择

若两个净量都不为零，内外项必然分开。两种情况各有两份相异的五步出口。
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


def Setup.internalExits (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ τ : Bits G v x l c) (i : K G v x l c) :=
  P.nextExit fs σ i ∧ P.nextExit fs τ i ∧
  ∃ j k, j ∉ P.bc ∧ k ∉ P.bc ∧
    (∀ r ∈ P.bc, toggleAt j σ r = σ r ∧ toggleAt k τ r = τ r) ∧
    P.start (toggleAt j σ) ≠ P.start (toggleAt k τ) ∧
    P.earlyWitness (toggleAt j σ) ∧ P.earlyWitness (toggleAt k τ)

def Setup.exteriorExits (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ τ : Bits G v x l c) (i : K G v x l c) :=
  (∃ a b, P.swapped fs σ τ i a b) ∧
  P.splitChanges σ τ i ∧ P.splitChanges τ σ i ∧
  (∃ j ∈ P.bc, σ j ≠ τ j ∧ P.outsideSize i < P.outsideSize j) ∧
  P.start (P.mix i σ τ) ≠ P.start (P.mix i τ σ) ∧
  P.earlyWitness (P.mix i σ τ) ∧ P.earlyWitness (P.mix i τ σ)

theorem Setup.tight_exterior (P : Setup G v x l f c)
    (hs : P.live σ) (hs' : P.live (toggleAt i σ))
    (ht : P.live τ) (ht' : P.live (toggleAt i τ))
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (nz : P.outerSum fs σ i ≠ 0) (nz' : P.outerSum fs τ i ≠ 0)
    (tight : (fs.flatMap (P.collarAt i)).length <
      6 * (P.outerSum fs σ i).natAbs + 6 * (P.outerSum fs τ i).natAbs + 6) :
    P.exteriorExits fs σ τ i := by
  obtain ⟨a,b,h⟩ := P.swapped_ports hs hs' ht ht' surface links go go' same same'
    diff fill nz nz' tight
  have k := P.swapped_symm surface same same' h
  have ch := P.swapped_changes hs hs' ht surface links same same' diff h nz
  have ch' := P.swapped_changes ht ht' hs surface links same' same (Ne.symm diff) k nz'
  have e := P.mix_early hs hs' ht surface links same same' diff h nz
  have e' := P.mix_early ht ht' hs surface links same' same (Ne.symm diff) k nz'
  refine ⟨⟨a,b,h⟩,ch,ch',P.deeper_change surface h ch,?_,P.early_wins e,P.early_wins e'⟩
  have mi : i ∈ P.bc := byContradiction fun n => diff ((same i n).trans (same' i n).symm)
  obtain ⟨y,my⟩ := P.bc_iff.mp mi
  intro eq
  have flip := (P.bit_eq (P.owner_tag my).2).mp (congrFun eq y)
  rw [P.mix_inside mi,P.mix_inside mi] at flip
  exact diff flip.symm

theorem Setup.tight_internal (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0)
    (tight : P.rest fs σ τ i ≤ 4 * (P.innerSum fs σ i true).natAbs ∨
      (fs.flatMap (P.collarAt i)).length ≤ 16 * (P.innerSum fs σ i true).natAbs) :
    P.internalExits fs σ τ i := by
  obtain ⟨s,t,j,k,mj,mk,stay,ne,n,m,w,r⟩ :=
    P.two_close_exits hs ht surface links fill go go' same same' diff nz tight
  exact ⟨s,t,j,k,mj,mk,stay,ne,⟨n,w⟩,m,r⟩

theorem Setup.sixteen_dichotomy (P : Setup G v x l f c)
    (hs : P.live σ) (hs' : P.live (toggleAt i σ))
    (ht : P.live τ) (ht' : P.live (toggleAt i τ))
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.net fs σ i ≠ 0) (nz' : P.net fs τ i ≠ 0)
    (small : (fs.flatMap (P.collarAt i)).length < 18) :
    (fs.flatMap (P.collarAt i)).length = 16 ∧
    (P.net fs σ i).natAbs = 10 ∧ (P.net fs τ i).natAbs = 10 ∧
    ((P.innerSum fs σ i true = 0 ∧ (P.outerSum fs σ i).natAbs = 1 ∧
      (P.outerSum fs τ i).natAbs = 1 ∧ P.exteriorExits fs σ τ i) ∨
    ((P.innerSum fs σ i true).natAbs = 1 ∧ P.outerSum fs σ i = 0 ∧ P.outerSum fs τ i = 0 ∧
      P.net fs σ i = P.net fs τ i ∧ P.internalExits fs σ τ i)) := by
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have go' : P.out τ i ≠ τ i := fun h => nz' (P.net_zero fs h)
  obtain ⟨m,eq⟩ := P.collar_even hs surface i
  have lo := P.local_sixteen hs hs' ht ht' surface links same same' diff nz nz'
  have fixed := P.inner_rigid hs ht surface go go' same same'
  have first := P.integer_balance hs surface go true
  have second := P.integer_balance ht surface go' true
  have both := P.shared_cost hs hs' ht surface go go' same same' diff
  refine ⟨by omega,by omega,by omega,?_⟩
  by_cases n : P.innerSum fs σ i true = 0
  · exact .inl ⟨n,by omega,by omega,P.tight_exterior hs hs' ht ht' surface links fill
      same same' diff go go' (by omega) (by omega) (by omega)⟩
  exact .inr ⟨by omega,by omega,by omega,by omega,P.tight_internal hs ht surface links fill
    same same' diff go go' n (.inr (by omega))⟩

end Xinghan.Joint
