import ThirteenTurnShift

/-!
# 外项各自需要初色 A、两行均未被根命中的低端点

即使两个见证的边相邻，扇区传递也不允许把同一个有向起点单位计入两行。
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

def Setup.clearA (P : Setup G v x l f c) (σ τ : Bits G v x l c) (u : V) :=
  P.doubleOff σ τ u ∧ P.faintA σ τ u ∧
    stamp (P.history σ u) 1 ∧ stamp (P.history τ u) 1

noncomputable def Setup.upperTag (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (p q : Bool) (u y : V) : Int :=
  P.turnPot σ τ p q u + if P.clearA σ τ u then branchSign (P.faith σ y) p q else 0

theorem Setup.upper_front (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) (p q : Bool) :
    (P.stride σ τ p q a b + P.upperTag σ τ p q b y - P.upperTag σ τ p q a y).natAbs ≤
      unitOf (P.clearA σ τ a) + unitOf (P.clearA σ τ b) := by
  have t0 := (P.frozen_zero hs ht same same' ab).mp a0
  have no : ¬ P.clearA σ τ a := fun k => k.2.1.2 a0
  have b0 := (P.collar_pair hs ab).1 0 a0
  by_cases both : P.doubleOff σ τ a
  case neg =>
    have n := mt (P.both_off_iff hs ht ab).mpr both
    have off : ¬ P.clearA σ τ b := fun k => n k.1
    simp [Setup.upperTag,Setup.turnPot,no,off,both,n,
      P.idle_stride hs ht go go' same same' diff ab my ya by' a0 both p q,unitOf]
  have both' := (P.both_off_iff hs ht ab).mp both
  have b7 := (Ten.seven_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
    (P.collar_avoid hs (P.collar_symm ab))).resolve_left (fun k => both.1 (iff_of_true a0 k))
  have z7 := (Ten.seven_edge (P.collar_pair ht ab) (P.collar_avoid ht ab)
    (P.collar_avoid ht (P.collar_symm ab))).resolve_left (fun k => both.2 (iff_of_true t0 k))
  let s := ¬ dimAt (stamp (P.history σ b)) ∧ stamp (P.history σ a) 4
  let t := ¬ dimAt (stamp (P.history σ b)) ∧ stamp (P.history τ a) 4
  have dy := (cut G v).symm ya
  have yb := (cut G v).symm by'
  have left (k : s) : P.clearA σ τ b ∧ P.faith σ y := by
    have off := mt (P.mid_bit hs (P.collar_symm ab)).mpr k.1
    obtain ⟨v,m,w,_⟩ := P.four_foot hs ht go go' diff ab my dy yb a0 t0 b7 z7 off k.2
    exact ⟨⟨both',⟨⟨fun h => both'.1 h.1,k.1⟩,b0⟩,v,w⟩,m⟩
  have right (k : t) : P.clearA σ τ b ∧ ¬ P.faith σ y := by
    have off := mt (P.mid_bit hs (P.collar_symm ab)).mpr k.1
    rw [P.half_mask hs ht] at off
    obtain ⟨w,_,v,m⟩ := P.four_foot ht hs go' go (Ne.symm diff) ab my dy yb t0 a0 z7 b7 off k.2
    exact ⟨⟨both',⟨⟨fun h => both'.1 h.1,k.1⟩,b0⟩,v,w⟩,m⟩
  have z : P.stride σ τ p q a b + P.turnPot σ τ p q b - P.turnPot σ τ p q a =
      orient p (2 * (-unitOf s)) + orient q (2 * (-unitOf t)) :=
    P.turn_stride hs ht go go' ab a0 t0 both p q
  by_cases h : P.clearA σ τ b
  · have lim := branch_limit p q (fun k => (left k).2) (fun k => (right k).2)
    simp only [Setup.upperTag,h,no,ite_true,ite_false,unitOf]
    omega
  have ns : ¬ s := fun k => h (left k).1
  have nt : ¬ t := fun k => h (right k).1
  simp [unitOf,ns,nt,orient] at z
  simp [Setup.upperTag,h,no,z,unitOf]

theorem Setup.upper_bound (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    (P.outerSum fs σ i).natAbs + (P.outerSum fs τ i).natAbs ≤
      P.appearances fs i (P.clearA σ τ) := by
  apply P.support_two hs ht surface (P.clearA σ τ) (P.upperTag σ τ)
  · intro p q u y z uy yz zu _ my mz
    unfold Setup.upperTag
    split
    next h =>
      rw [P.one_transfer hs h.2.2.1 my mz uy ((cut G v).symm zu) ((cut G v).symm yz)]
    rfl
  intro p q a b y ab my ya by' a0
  exact P.upper_front hs ht go go' same same' diff ab my ya by' a0 p q

end Xinghan.Joint
