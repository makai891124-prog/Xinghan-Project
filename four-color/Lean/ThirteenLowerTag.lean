import ThirteenStride

/-! 初色 D 的低端点。两份内侧信号相反，哪一行可能有事件由同一扇区的信号决定。 -/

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

noncomputable def branchSign (X : Prop) (p q : Bool) : Int :=
  if X then orient p 1 else orient q 1

theorem branch_limit (p q : Bool) {X s t : Prop}
    (left : s → X) (right : t → ¬ X) :
    (orient p (2 * (-unitOf s)) + orient q (2 * (-unitOf t)) + branchSign X p q).natAbs ≤ 1 := by
  unfold unitOf branchSign orient
  by_cases h : X
  · simp only [h,mt right (not_not.mpr h),ite_false,ite_true]
    split <;> split <;> split <;> omega
  simp only [h,mt left h,ite_false]
  split <;> split <;> split <;> omega

noncomputable def Setup.lowerTag (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (p q : Bool) (u y : V) : Int :=
  if P.doubleOff σ τ u ∧ P.pole σ u then -branchSign (P.faith σ y) p q else 0

theorem Setup.lower_front (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) (p q : Bool) :
    (P.stride σ τ p q a b + P.lowerTag σ τ p q b y - P.lowerTag σ τ p q a y).natAbs ≤
      unitOf (P.faintD σ τ a) + unitOf (P.faintD σ τ b) := by
  have t0 := (P.frozen_zero hs ht same same' ab).mp a0
  have lo : 0 ≤ unitOf (P.faintD σ τ a) := unit_nonneg _
  have lo' : 0 ≤ unitOf (P.faintD σ τ b) := unit_nonneg _
  have bn : ¬ P.pole σ b := fun k => (P.collar_pair hs ab).1 0 a0 k.1
  have eb : P.lowerTag σ τ p q b y = 0 := ite_eq_right (fun k => bn k.2)
  rw [eb,Int.add_zero]
  by_cases both : P.doubleOff σ τ a
  case neg =>
    rw [P.idle_stride hs ht go go' same same' diff ab my ya by' a0 both,
      show P.lowerTag σ τ p q a y = 0 from ite_eq_right (fun h => both h.1)]
    omega
  by_cases hi : mask (P.half σ) a = (f B).1
  · have hi' := hi
    rw [P.half_mask hs ht] at hi'
    have no := show ¬ P.pole σ a from fun k => k.2.2 hi
    have z : P.stride σ τ p q a b = 0 := by
      simp [Setup.stride,orient,(P.high_bit hs ab a0 hi).1,(P.high_bit ht ab t0 hi').1]
    rw [z,show P.lowerTag σ τ p q a y = 0 from ite_eq_right (fun h => no h.2)]
    omega
  have ht' := hi
  rw [P.half_mask hs ht] at ht'
  have pole : P.pole σ a := ⟨a0,fun k => both.1 (iff_of_true a0 k),hi⟩
  have alt : P.pole τ a := ⟨t0,fun k => both.2 (iff_of_true t0 k),ht'⟩
  have good : P.faintD σ τ a := ⟨⟨fun k => both.1 k.1,mt (P.mid_bit hs ab).mp hi⟩,a0⟩
  obtain ⟨m,r⟩ := P.low_bit hs go ab pole
  obtain ⟨n,s⟩ := P.low_bit ht go' ab alt
  have dy := (cut G v).symm ya
  have yb := (cut G v).symm by'
  have mark := P.mark_opposite hs ht diff ab.1 dy my a0 alt
  have before := (P.pole_neighbor hs go ab pole).1
  have after := (P.pole_neighbor ht go' ab alt).1
  have left (h : stamp (P.history σ b) 3) : P.faith σ y :=
    byContradiction fun k => (m.mp (P.anti_slot hs ab my dy yb a0 hi before k).1) h
  have right (h : stamp (P.history τ b) 3) : ¬ P.faith σ y :=
    mark.mp (byContradiction fun k => (n.mp (P.anti_slot ht ab my dy yb t0 ht' after k).1) h)
  have lim := branch_limit p q left right
  unfold Setup.stride
  rw [r,s,show P.lowerTag σ τ p q a y = -branchSign (P.faith σ y) p q from
    ite_eq_left ⟨both,pole⟩,Int.sub_neg,show unitOf (P.faintD σ τ a) = 1 from ite_eq_left good]
  omega

theorem Setup.lower_bound (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    (P.outerSum fs σ i).natAbs + (P.outerSum fs τ i).natAbs ≤
      P.appearances fs i (P.faintD σ τ) := by
  apply P.support_two hs ht surface (P.faintD σ τ) (P.lowerTag σ τ)
  · intro p q u y z uy yz zu out my mz
    unfold Setup.lowerTag
    split
    next h =>
      have ad : mask c u ≠ (f B).1 := fun k => out (P.owners_along my ((cut G v).symm uy) k)
      rw [P.pole_transfer hs go ad h.2 my mz uy ((cut G v).symm zu) ((cut G v).symm yz)]
    rfl
  intro p q a b y ab my ya by' a0
  exact P.lower_front hs ht go go' same same' diff ab my ya by' a0 p q

end Xinghan.Joint
