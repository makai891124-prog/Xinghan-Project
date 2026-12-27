import ThirteenMixedRead

/-! 同一张三角面上的两种相反初值。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time Clock Avoid Stamp Edge)
open Xinghan.ReturnOrder (Frozen)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}

theorem Setup.read_mixed (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (on' : P.alignedAt σ a) (off : ¬ P.alignedAt τ a)
    (a0 : stamp (P.history σ a) 0) (t0 : stamp (P.history τ a) 0) :
    (dimAt (stamp (P.history σ a)) → P.oppPass τ a b y = 0 ∨
      P.oppPass τ a b y = 2 ∧ stamp (P.history τ b) 1 ∧ stamp (P.history τ b) 4) ∧
    (¬ dimAt (stamp (P.history σ a)) → P.oppPass τ a b y = 1) := by
  have ba := P.collar_symm ab
  obtain ⟨ly,la⟩ := P.finite.2 _ _ ya
  have ay := (cut G v).symm ya
  have yb := (cut G v).symm by'
  have lb := (P.finite.2 _ _ by').1
  have rep : P.oppPass τ a b y = passNumber (stamp (P.history τ a)) (stamp (P.history τ y)) -
      passNumber (stamp (P.history τ b)) (stamp (P.history τ y)) := by
    have oy := P.open_time ht ly
    have m := P.seam_ends ht my go' ly
    rw [Setup.oppPass,ite_eq_right off,pass_number (P.open_time ht la) oy m,
      pass_number (P.open_time ht lb) oy m]
  constructor
  · intro high
    have big := (P.same_dim hs ht la).mp high
    have r := P.opp_allow ht go' ab my ya by' t0
    rcases r with r|⟨_,r,_⟩|⟨h,_⟩
    · exact Or.inl r
    · exact Or.inr ⟨r,pass_large big (rep.symm.trans r)⟩
    · exact False.elim (h big)
  intro low
  have read := P.read_anchor hs go ab my ay yb a0 (P.low_readable hs ab a0 (on'.mp a0) low)
  have ne : P.start σ y ≠ P.start τ y := mt (P.bit_eq (P.owner_tag my).2).mp diff
  have second : ¬ ((stamp (P.history τ y) 3 ∨ stamp (P.history τ y) 4) ↔
      P.history τ y 0 = C) := by
    have e : P.start τ y = f C ↔ P.history τ y 0 = C := by
      have t : f (P.history τ y 0) = P.start τ y := P.history_ink ht 0 (by decide) y
      rw [← t]
      exact ⟨fun h => P.chart.separate h,congrArg _⟩
    rw [← e,← P.fifth_bc ht ly,← P.half_mask hs ht,← read]
    have cs := P.start_inside my σ
    have ct := P.start_inside my τ
    grind only
  have s := P.tri_ends ht my ly
  rw [ite_eq_right go'] at s
  have g := (P.collar_clock ht ab).sparse
  have h := (P.collar_clock ht ba).sparse
  have p := P.collar_pair ht ab
  have b0 := p.1 0 t0
  have t7 : ¬ stamp (P.history τ a) 7 := fun m => off (iff_of_true t0 m)
  have v7 := (Ten.seven_edge p (P.collar_avoid ht ab) (P.collar_avoid ht ba)).resolve_left t7
  have t2 : ¬ stamp (P.history τ a) 2 := (g 0 t0).2
  obtain ⟨t3,t4⟩ := not_or.mp (mt (P.same_dim hs ht la).mpr low)
  have t5 : ¬ stamp (P.history τ a) 5 := by
    intro t
    have e := (P.hinge_iff ht la).mpr ⟨t3,t4,fun w => t2 (w.mpr t)⟩
    rw [← P.equal_H hs ht la,P.syncH_zero hs ab a0 (on'.mp a0)] at e
    contradiction
  have n : stamp (P.history τ b) 3 ∨ stamp (P.history τ b) 4 ∨ stamp (P.history τ b) 5 :=
    (p.2 3).resolve_left (not_or.mpr ⟨t3,not_or.mpr ⟨t4,t5⟩⟩)
  rw [rep]
  exact pass_low_read t0 (g 0 t0).1 t2 t3 t4 t5 t7 (P.collar_avoid ht ab).1
    b0 (h 1) (h 2) (fun m => (h 3 m).1) (fun m => (h 5 m).2 v7)
    (fun m => (h 6 m).1 v7) v7 (P.tri_windows ht ba yb ay) s (P.tri_one ht ba yb b0) n second

noncomputable def Setup.crossPot (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (a : V) : Int :=
  let U := stamp (P.history σ a)
  let T := stamp (P.history τ a)
  if U 0 then unitOf (U 3) - unitOf (U 4)
  else 2 * P.syncH σ a - 2 * unitOf (U 3 ∧ T 1 ∧ T 4)

theorem Setup.single_read (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (on' : P.alignedAt σ a) (off : ¬ P.alignedAt τ a)
    (a0 : stamp (P.history σ a) 0) (t0 : stamp (P.history τ a) 0) :
    (4 * P.sameDet σ a b - (P.crossPot σ τ b - P.crossPot σ τ a) -
      P.oppPass τ a b y).natAbs ≤ 1 := by
  obtain ⟨high,low⟩ := P.read_mixed hs ht go go' diff ab my ya by' on' off a0 t0
  let U := stamp (P.history σ a)
  let V := stamp (P.history σ b)
  let Y := stamp (P.history τ b)
  have p := P.collar_pair hs ab
  have b0 := p.1 0 a0
  have a7 := on'.mp a0
  have lb := (P.finite.2 _ _ by').1
  have h : P.syncH σ b = 0 ∨ P.syncH σ b = 1 := by unfold Setup.syncH; split <;> simp
  have q : P.syncH σ b = 1 → ¬ V 3 ∧ ¬ V 4 ∧ (U 3 ∨ U 4) := by
    intro hit
    obtain ⟨n3,n4,k⟩ := (P.hinge_iff hs lb).mp hit
    refine ⟨n3,n4,?_⟩
    have g := (P.collar_clock hs ab).sparse
    have a2 : ¬ U 2 := (g 0 a0).2
    have a5 : ¬ U 5 := fun e => (g 5 e).2 a7
    have t : (U 2 ∨ U 3 ∨ U 4) ∨ V 2 ∨ V 3 ∨ V 4 := p.2 2
    have w : (U 3 ∨ U 4 ∨ U 5) ∨ V 3 ∨ V 4 ∨ V 5 := p.2 3
    change ¬ (V 2 ↔ V 5) at k
    grind only
  have hi : U 3 ∨ U 4 → P.oppPass τ a b y = 0 ∨ P.oppPass τ a b y = 2 ∧ Y 1 ∧ Y 4 := high
  have lo : ¬ (U 3 ∨ U 4) → P.oppPass τ a b y = 1 := low
  have two : Y 4 → V 3 ∨ V 4 := fun e => (P.same_dim hs ht lb).mpr (Or.inr e)
  have e3 : U 3 → ¬ V 3 := p.1 3
  have e4 : U 4 → ¬ V 4 := p.1 4
  have x : U 3 → ¬ U 4 := fun e => ((P.collar_clock hs ab).sparse 3 e).1
  rw [P.det_forward hs ab on' a0]
  simp only [Setup.crossPot,b0,a0,ite_false,ite_true]
  change (4 * (unitOf (U 4) * P.syncH σ b) -
    (2 * P.syncH σ b - 2 * unitOf (V 3 ∧ Y 1 ∧ Y 4) - (unitOf (U 3) - unitOf (U 4))) -
    P.oppPass τ a b y).natAbs ≤ 1
  unfold unitOf
  rcases h with h|h <;> rw [h] <;> split <;> split <;> split <;> first | omega | grind only

end Xinghan.Joint
