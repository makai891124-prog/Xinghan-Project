import ThirteenRawTally

/-!
# 一组端点能否同时承担两个外项

p、q 为两行独立的定向。将外项的两倍加上跨边势的差，
其绝对值若由两端标记之和控制，则整表中每个端点起点出现至多负担一个单位。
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

noncomputable def Setup.stride (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (p q : Bool) (a b : V) :=
  orient p (2 * P.drift σ a b) + orient q (2 * P.drift τ a b)

theorem Setup.stride_sum (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (p q : Bool) (L : List (Edge V)) :
    lineSum (P.stride σ τ p q) L =
      orient p (2 * lineSum (P.drift σ) L) + orient q (2 * lineSum (P.drift τ) L) := by
  induction L with
  | nil => simp [lineSum,orient]
  | cons edge L ih =>
    obtain ⟨a,b⟩ := edge
    simp only [line_cons,ih,Setup.stride]
    unfold orient
    split <;> split <;> omega

theorem Setup.support_two (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ) (surface : Surface (cut G v).edge x fs)
    (S : V → Prop) (T : Bool → Bool → V → V → Int)
    (stay : ∀ p q u y z, (cut G v).edge u y → (cut G v).edge y z → (cut G v).edge z u →
      P.owner u ≠ some i → P.owner y = some i → P.owner z = some i → T p q u y = T p q u z)
    (front : ∀ p q a b y, P.collar i a b → P.owner y = some i →
      (cut G v).edge y a → (cut G v).edge b y → stamp (P.history σ a) 0 →
      (P.stride σ τ p q a b + T p q b y - T p q a y).natAbs ≤ unitOf (S a) + unitOf (S b)) :
    (P.outerSum fs σ i).natAbs + (P.outerSum fs τ i).natAbs ≤ P.appearances fs i S := by
  have bound (p q : Bool) :
      (lineSum (P.stride σ τ p q) (fs.flatMap (P.collarAt i))).natAbs ≤
        lineSum (fun a b => unitOf (S a) + unitOf (S b)) (fs.flatMap (P.collarAt i)) := by
    apply P.incidence_bound surface i (T p q) _ _ (stay p q)
    intro a b y ab my ya by'
    rcases Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
      (P.collar_avoid hs (P.collar_symm ab)) with a0|b0
    · exact front p q a b y ab my ya by' a0
    have rev := front p q b a y (P.collar_symm ab) my ((cut G v).symm by') ((cut G v).symm ya) b0
    unfold Setup.stride orient at rev ⊢
    rw [P.drift_swap hs ab,P.drift_swap ht ab] at rev
    cases p <;> cases q <;> simp only [ite_true,Bool.false_eq_true,ite_false] at rev ⊢ <;> omega
  have both (L : List (Edge V)) :
      lineSum (fun a b => unitOf (S a) + unitOf (S b)) L =
        2 * lineSum (fun a _ => unitOf (S a)) L +
        lineSum (fun a b => unitOf (S b) - unitOf (S a)) L := by
    induction L with
    | nil => simp [lineSum]
    | cons edge L ih =>
      obtain ⟨a,b⟩ := edge
      simp only [line_cons,ih]
      omega
  specialize bound (decide (0 ≤ P.outerSum fs σ i)) (decide (0 ≤ P.outerSum fs τ i))
  rw [P.stride_sum,both,P.collar_gradient hs surface i (fun a => unitOf (S a))] at bound
  unfold Setup.appearances Setup.outerSum
  unfold orient Setup.outerSum at bound
  simp only [decide_eq_true_eq] at bound
  split at bound <;> split at bound <;> omega

theorem Setup.skip_off (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) (t0 : stamp (P.history τ a) 0)
    (no : ¬ P.doubleOff σ τ a) : P.drift σ a b = 0 := by
  by_cases s : P.alignedAt σ a
  · exact ite_eq_left s
  exact P.turned_pole hs ht go diff ab my ((cut G v).symm ya) ((cut G v).symm by')
    a0 t0 s (byContradiction (fun t => no ⟨s,t⟩))

theorem Setup.both_off_iff (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (ab : P.collar i a b) : P.doubleOff σ τ a ↔ P.doubleOff σ τ b :=
  and_congr (not_congr (P.align_iff hs ab)) (not_congr (P.align_iff ht ab))

theorem Setup.idle_stride (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0)
    (no : ¬ P.doubleOff σ τ a) (p q : Bool) : P.stride σ τ p q a b = 0 := by
  have t0 := (P.frozen_zero hs ht same same' ab).mp a0
  have da := P.skip_off hs ht go' diff ab my ya by' a0 t0 no
  have db := P.skip_off ht hs go (Ne.symm diff) ab my ya by' t0 a0 (fun k => no ⟨k.2,k.1⟩)
  simp [Setup.stride,da,db,orient]

end Xinghan.Joint
