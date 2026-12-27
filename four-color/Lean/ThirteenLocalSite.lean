import ThirteenNextGate

/-!
# 把严格亏量定位到一条有向对边，或定位到一次五步出口

两种位置都在同一张图。第一种对该边的所有合法第三点同时成立。
第二种给出距原起点一个 AD 位的另一份实现。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Link Two)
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

def Setup.lossSite (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ τ : Bits G v x l c) (i : K G v x l c) :=
  ∃ a b, (a,b) ∈ fs.flatMap (P.collarAt i) ∧ ¬ P.sharedAD σ τ a ∧
      P.port σ a ∧ P.collar i a b ∧
      ∀ y, P.owner y = some i → (cut G v).edge y a → (cut G v).edge b y →
      (2 * (P.oppPass σ a b y + P.oppPass τ a b y -
        (P.sharedPot σ τ a - P.sharedPot σ τ b)) - (P.mark σ τ b y - P.mark σ τ a y)).natAbs < 2

theorem Setup.site_or_exit (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0) :
    (P.lossSite fs σ τ i ∧
      4 * (P.innerSum fs σ i true).natAbs + 2 ≤ P.rest fs σ τ i ∧
      16 * (P.innerSum fs σ i true).natAbs + 2 ≤ (fs.flatMap (P.collarAt i)).length) ∨
    P.nextExit fs σ i := by
  rcases P.local_port hs surface links fill go nz with ⟨a,d,g,k⟩|out
  · refine .inl ⟨?_,P.strict_length hs ht surface go go' same same' diff nz g k⟩
    obtain ⟨b,m⟩ := P.flag_site _ hs surface g k
    have off : ¬ P.sharedAD σ τ a := fun z => k.1 (z.1.mpr k.2.2)
    have ab := P.mem_collar surface m
    refine ⟨a,b,m,off,k,ab,?_⟩
    intro y my ya by'
    have t := P.mark_any hs ht surface go go' same same' diff nz ab my ya by'
    have r := unit_nonneg (P.port σ b)
    simp only [Setup.portCost,show unitOf (P.port σ a) = 1 from ite_eq_left k,
      show unitOf (¬ P.sharedAD σ τ a) = 1 from ite_eq_left off] at t
    omega
  exact .inr out

def Setup.nearFive (P : Setup G v x l f c) (σ : Bits G v x l c) (i : K G v x l c) :=
  ∀ u j z, (cut G v).edge u z → P.owner z = some i →
    mask c u ≠ (f B).1 → tag (cut G v).edge (lanePin x l) c u = some j →
    Fixed.Stuck5 G v x f (P.start (toggleAt j σ))

theorem Setup.near_defect (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0) (near : P.nearFive σ i) :
    P.lossSite fs σ τ i ∧
      4 * (P.innerSum fs σ i true).natAbs + 2 ≤ P.rest fs σ τ i ∧
      16 * (P.innerSum fs σ i true).natAbs + 2 ≤ (fs.flatMap (P.collarAt i)).length := by
  rcases P.site_or_exit hs ht surface links fill go go' same same' diff nz with e|out
  · exact e
  obtain ⟨u,j,z,_,e,_,_,_,uz,ad,tj,_,_,_,h⟩ := out
  exact (h (near u j z uz e.1 ad tj)).elim

theorem Setup.next_witness (P : Setup G v x l f c) (k : P.nextExit fs σ i) :
    i ∈ P.bc ∧ ∃ j, j ∉ P.bc ∧
      (∀ r ∈ P.bc, toggleAt j σ r = σ r) ∧
      ¬ Fixed.Stuck5 G v x f (P.start (toggleAt j σ)) ∧
      Twin.Witness G v x l f (P.start (toggleAt j σ)) := by
  obtain ⟨u,j,z,_,e,_,_,_,_,ad,tj,_,_,_,h⟩ := k
  have out : j ∉ P.bc := fun m => ad (P.bc_member m ((tag_mem_iff j u).mp tj))
  have ok := valid (pin := lanePin x l) P.proper (toggleAt j σ)
  exact ⟨P.bc_iff.mpr ⟨z,e.1⟩,j,out,fun r mr => ReturnOrder.set_off _ _
    (fun eq => out (eq ▸ mr)),h,
    Twin.first_witness P.wheel P.finite ok.1 (Twin.chart_of_same P.chart ok.2.1) h⟩

theorem Setup.rest_swap (P : Setup G v x l f c) :
    P.rest fs τ σ i = P.rest fs σ τ i := by
  simp only [Setup.rest,Setup.sharedAD,and_comm]

/-- 余项或全长达到下界，迫使两种方向各有一个不同的提前退出起点。
两次所翻的 AD 位可以相同。 -/
theorem Setup.two_close_exits (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0)
    (tight : P.rest fs σ τ i ≤ 4 * (P.innerSum fs σ i true).natAbs ∨
      (fs.flatMap (P.collarAt i)).length ≤ 16 * (P.innerSum fs σ i true).natAbs) :
    P.nextExit fs σ i ∧ P.nextExit fs τ i ∧
    ∃ j k, j ∉ P.bc ∧ k ∉ P.bc ∧
      (∀ r ∈ P.bc, toggleAt j σ r = σ r ∧ toggleAt k τ r = τ r) ∧
      P.start (toggleAt j σ) ≠ P.start (toggleAt k τ) ∧
      ¬ Fixed.Stuck5 G v x f (P.start (toggleAt j σ)) ∧
      ¬ Fixed.Stuck5 G v x f (P.start (toggleAt k τ)) ∧
      Twin.Witness G v x l f (P.start (toggleAt j σ)) ∧
      Twin.Witness G v x l f (P.start (toggleAt k τ)) := by
  have eq := P.inner_rigid hs ht surface go go' same same'
  have left := (P.site_or_exit hs ht surface links fill go go' same same' diff nz).resolve_left
    (fun h => by obtain ⟨_,a,b⟩ := h; omega)
  have nz' : P.innerSum fs τ i true ≠ 0 := eq ▸ nz
  have right := (P.site_or_exit ht hs surface links fill go' go same' same (Ne.symm diff) nz').resolve_left
    (fun h => by
      obtain ⟨_,a,b⟩ := h
      rw [P.rest_swap] at a
      omega)
  obtain ⟨r,j,aj,old,n,win⟩ := P.next_witness left
  obtain ⟨_,k,ak,new,m,yes⟩ := P.next_witness right
  refine ⟨left,right,j,k,aj,ak,fun u h => ⟨old u h,new u h⟩,?_,n,m,win,yes⟩
  intro sameStart
  obtain ⟨u,mu⟩ := P.bc_iff.mp r
  exact diff ((old i r).symm.trans (((P.bit_eq (P.owner_tag mu).2).mp (congrFun sameStart u)).trans
    (new i r)))

end Xinghan.Joint
