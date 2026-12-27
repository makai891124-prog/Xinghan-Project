import ThirteenStrict

/-! 外项的共同预算。把两份起点上能连到 p、但没有事件的入口取并集。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time Edge)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}

def Setup.acts (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (b : V) :=
  ∃ d, P.collar i b d ∧ P.moveEvent σ d b

def Setup.spare (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (b : V) :=
  runHit G v x f (P.start σ) 0 b ∧ ¬ P.acts σ i b

def Setup.reserve (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (i : K G v x l c) (b : V) := P.spare σ i b ∨ P.spare τ i b

theorem Setup.spare_high (P : Setup G v x l f c)
    (hs : P.live σ) (go : P.out σ i ≠ σ i) (db : P.collar i d b)
    (d0 : stamp (P.history σ d) 0) (anti : ¬ P.alignedAt σ d)
    (sp : P.spare σ i b) : mask (P.half σ) d = (f B).1 := by
  apply byContradiction
  intro low
  have pole : P.pole σ d := ⟨d0,fun m => anti (iff_of_true d0 m),low⟩
  have bd := P.collar_symm db
  have b1 := ((P.opening hs bd).1.mp sp.1).2
  have b3 := not_not.mp (mt (P.low_bit hs go db pole).1.mpr b1)
  exact sp.2 ⟨d,bd,(P.pole_neighbor hs go db pole).2.mpr b3⟩

theorem Setup.reserve_at (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ) (db : P.collar i d b)
    (d0 : stamp (P.history σ d) 0) (t0 : stamp (P.history τ d) 0) :
    ¬ P.reserve σ τ i d := by
  intro h
  rcases h with k|k
  · exact ((P.opening hs db).1.mp k.1).1 d0
  · exact ((P.opening ht db).1.mp k.1).1 t0

noncomputable def Setup.keep1 (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (i : K G v x l c) (u y : V) : Int :=
  if P.reserve σ τ i u then
    if P.alignedAt σ u ∨ P.alignedAt τ u then 0
    else if stamp (P.history σ u) 3 then 4 else 2
  else P.firstLevel σ τ (fun _ => False) u y

noncomputable def Setup.keep2 (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (i : K G v x l c) (u y : V) : Int :=
  if P.reserve σ τ i u then
    if P.alignedAt σ u ∨ P.alignedAt τ u then 0
    else if stamp (P.history τ u) 3 then 2 else 0
  else P.scale2 σ τ u y

theorem Setup.reserve_exact (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (db : P.collar i d b) (my : P.owner y = some i)
    (dy : (cut G v).edge d y) (yb : (cut G v).edge y b)
    (d0 : stamp (P.history σ d) 0) (t0 : stamp (P.history τ d) 0)
    (sp : P.reserve σ τ i b) :
    P.drift σ d b = 0 ∧ P.drift τ d b = 0 ∧
    P.keep1 σ τ i b y = P.keep1 σ τ i d y ∧ P.keep2 σ τ i b y = P.keep2 σ τ i d y := by
  have no := P.reserve_at hs ht db d0 t0
  have ls := P.align_iff hs db
  have lt := P.align_iff ht db
  simp only [Setup.keep1,Setup.keep2,sp,no,ite_true,ite_false,Setup.firstLevel,Setup.scale2,
    ← ls,← lt,d0]
  by_cases on : P.alignedAt σ d ∨ P.alignedAt τ d
  · simp only [on,ite_true,and_true]
    constructor
    · by_cases s : P.alignedAt σ d
      · simp [Setup.drift,s]
      exact P.turned_pole hs ht go' diff db my dy yb d0 t0 s (on.resolve_left s)
    · by_cases s : P.alignedAt τ d
      · simp [Setup.drift,s]
      exact P.turned_pole ht hs go (Ne.symm diff) db my dy yb t0 d0 s (on.resolve_right s)
  obtain ⟨s,t⟩ := not_or.mp on
  have high : mask (P.half σ) d = (f B).1 := by
    rcases sp with r|r
    · exact P.spare_high hs go db d0 s r
    rw [P.half_mask hs ht]
    exact P.spare_high ht go' db t0 t r
  have high' := high
  rw [P.half_mask hs ht] at high'
  have pole : ¬ P.pole σ d := fun p => p.2.2 high
  obtain ⟨a,a'⟩ := P.high_bit hs db d0 high
  obtain ⟨k,k'⟩ := P.high_bit ht db t0 high'
  simp only [on,ite_false,pole,a,k,true_and]
  by_cases m : mask (P.half σ) b = (f B).1
  · have n := m
    rw [P.half_mask hs ht] at n
    simp only [a' m,k' n,and_self]
  have n := m
  rw [P.half_mask hs ht] at n
  have bd := P.collar_symm db
  have b7 := (Ten.seven_edge (P.collar_pair hs db) (P.collar_avoid hs db)
    (P.collar_avoid hs bd)).resolve_left (fun k => s (iff_of_true d0 k))
  have z7 := (Ten.seven_edge (P.collar_pair ht db) (P.collar_avoid ht db)
    (P.collar_avoid ht bd)).resolve_left (fun k => t (iff_of_true t0 k))
  have one : ¬ stamp (P.history σ b) 1 ∨ ¬ stamp (P.history τ b) 1 :=
    sp.imp (fun r => ((P.opening hs bd).1.mp r.1).2) (fun r => ((P.opening ht bd).1.mp r.1).2)
  have da := P.four_foot hs ht go go' diff db my dy yb d0 t0 b7 z7 m
  have dk := P.four_foot ht hs go' go (Ne.symm diff) db my dy yb t0 d0 z7 b7 n
  have nb := not_or.mp (mt (P.mid_bit hs bd).mp m)
  have nz := not_or.mp (mt (P.mid_bit ht bd).mp n)
  grind only

/-! 两种方向用同一个并集扣除入口，不把同一处重复扣除。 -/

noncomputable def Setup.stretch (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (p q : Bool) (a b : V) :=
  orient p (6 * P.drift σ a b) + orient q (6 * P.drift τ a b)

noncomputable def Setup.supportRead (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (i : K G v x l c) (p q : Bool) (a y : V) :=
  orient p (P.keep1 σ τ i a y) + orient q (P.keep2 σ τ i a y)

def Setup.idle (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (i : K G v x l c) (a : V) :=
  ¬ stamp (P.history σ a) 0 ∧ ¬ P.reserve σ τ i a ∧
    (P.alignedAt σ a ∨ P.alignedAt τ a)

noncomputable def Setup.room (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (i : K G v x l c) (a b : V) :=
  1 - unitOf (P.reserve σ τ i a) - unitOf (P.reserve σ τ i b)
    - unitOf (P.idle σ τ i a) - unitOf (P.idle σ τ i b)

theorem Setup.unmarked_front (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (db : P.collar i d b) (my : P.owner y = some i)
    (dy : (cut G v).edge d y) (yb : (cut G v).edge y b)
    (d0 : stamp (P.history σ d) 0) (t0 : stamp (P.history τ d) 0) (p q : Bool) :
    (P.stretch σ τ p q d b + P.supportRead σ τ i p q b y -
      P.supportRead σ τ i p q d y).natAbs ≤ P.room σ τ i d b := by
  have no := P.reserve_at hs ht db d0 t0
  have cd : ¬ P.idle σ τ i d := fun h => h.1 d0
  by_cases sp : P.reserve σ τ i b
  · obtain ⟨a,k,t,r⟩ := P.reserve_exact hs ht go go' diff db my dy yb d0 t0 sp
    have cb : ¬ P.idle σ τ i b := fun h => h.2.1 sp
    simp [Setup.room,Setup.stretch,Setup.supportRead,a,k,t,r,sp,no,cd,cb,unitOf,orient]
  by_cases cb : P.idle σ τ i b
  · have onb := cb.2.2
    have ond := onb.imp (P.align_iff hs db).mpr (P.align_iff ht db).mpr
    have ds : P.drift σ d b = 0 := by
      by_cases e : P.alignedAt σ d
      · exact ite_eq_left e
      exact P.turned_pole hs ht go' diff db my dy yb d0 t0 e (ond.resolve_left e)
    have dt : P.drift τ d b = 0 := by
      by_cases e : P.alignedAt τ d
      · exact ite_eq_left e
      exact P.turned_pole ht hs go (Ne.symm diff) db my dy yb t0 d0 e (ond.resolve_right e)
    simp [Setup.room,Setup.stretch,Setup.supportRead,Setup.keep1,Setup.keep2,Setup.firstLevel,
      Setup.scale2,ds,dt,sp,no,onb,ond,cd,cb,unitOf,orient]
  have e := P.levels_jump hs ht go go' diff db my dy yb d0 t0 (fun _ => False) (fun _ => id) (fun _ => id)
  unfold smallPair at e
  simp only [show unitOf False = 0 by simp [unitOf]] at e
  simp only [Setup.room,Setup.stretch,Setup.supportRead,Setup.keep1,Setup.keep2,no,sp,cd,cb,
    ite_false,show unitOf False = 0 by simp [unitOf]]
  cases p <;> cases q <;> simp only [orient,ite_true,ite_false,Bool.false_eq_true] at e ⊢ <;> omega

noncomputable def Setup.reserves (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ τ : Bits G v x l c) (i : K G v x l c) :=
  lineSum (fun a _ => unitOf (P.reserve σ τ i a)) (fs.flatMap (P.collarAt i))

theorem Setup.room_cover (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    6 * (P.outerSum fs σ i).natAbs + 6 * (P.outerSum fs τ i).natAbs ≤
      lineSum (P.room σ τ i) (fs.flatMap (P.collarAt i)) := by
  have le (p q : Bool) :
      (lineSum (P.stretch σ τ p q) (fs.flatMap (P.collarAt i))).natAbs ≤
        lineSum (P.room σ τ i) (fs.flatMap (P.collarAt i)) := by
    apply P.incidence_bound surface i (P.supportRead σ τ i p q)
    · intro u y z uy yz zu off my mz
      obtain ⟨e,h⟩ := P.levels_transfer hs ht go (fun _ => False) off my mz uy ((cut G v).symm zu) ((cut G v).symm yz)
      simp only [Setup.supportRead,Setup.keep1,Setup.keep2,e,h]
    · intro a b y ab my ya by'
      have t {z} (ad : mask c z ≠ (f B).1) : stamp (P.history σ z) 0 → stamp (P.history τ z) 0 := by
        rw [P.initial_d hs,P.initial_d ht,P.frozen_ad same same' ad]
        exact id
      rcases Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
          (P.collar_avoid hs (P.collar_symm ab)) with a0|b0
      · exact P.unmarked_front hs ht go go' diff ab my ((cut G v).symm ya) ((cut G v).symm by')
          a0 (t ab.1 a0) p q
      have r := P.unmarked_front hs ht go go' diff (P.collar_symm ab) my by' ya
        b0 (t ab.2.1 b0) p q
      unfold Setup.room Setup.stretch at r ⊢
      rw [P.drift_swap hs ab,P.drift_swap ht ab] at r
      cases p <;> cases q <;> simp only [orient,ite_true,ite_false,Bool.false_eq_true] at r ⊢ <;> omega
  have total (p q : Bool) (L : List (Edge V)) :
      lineSum (P.stretch σ τ p q) L =
      orient p (6 * lineSum (P.drift σ) L) + orient q (6 * lineSum (P.drift τ) L) := by
    induction L with
    | nil => simp [orient,lineSum]
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      simp only [line_cons,ih,Setup.stretch]
      unfold orient
      split <;> split <;> omega
  specialize le (decide (0 ≤ P.outerSum fs σ i)) (decide (0 ≤ P.outerSum fs τ i))
  rw [total] at le
  unfold orient Setup.outerSum at le
  unfold Setup.outerSum
  simp only [decide_eq_true_eq] at le
  split at le <;> split at le <;> omega

theorem Setup.two_account (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    6 * (P.outerSum fs σ i).natAbs + 6 * (P.outerSum fs τ i).natAbs +
    2 * P.reserves fs σ τ i +
    2 * lineSum (fun a _ => unitOf (P.idle σ τ i a)) (fs.flatMap (P.collarAt i)) ≤ ((fs.flatMap (P.collarAt i)).length : Int) := by
  have h := P.room_cover hs ht surface go go' same same' diff
  let C (u : V) := unitOf (P.reserve σ τ i u)
  let D (u : V) := unitOf (P.idle σ τ i u)
  have cost (L : List (Edge V)) : lineSum (P.room σ τ i) L = (L.length : Int)
      - 2 * lineSum (fun a _ => C a) L - lineSum (fun a b => C b - C a) L
      - 2 * lineSum (fun a _ => D a) L - lineSum (fun a b => D b - D a) L := by
    induction L with
    | nil => simp [lineSum]
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      simp only [line_cons,ih,List.length_cons,Setup.room,C,D]
      omega
  rw [cost,P.collar_gradient hs surface i C,P.collar_gradient hs surface i D] at h
  unfold Setup.reserves
  unfold C D at h
  omega

theorem Setup.reserve_front (P : Setup G v x l f c) (hs : P.live σ) (_hs' : P.live (toggleAt i σ)) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (db : P.collar i d b) (my : P.owner y = some i)
    (dy : (cut G v).edge d y) (yb : (cut G v).edge y b)
    (d0 : stamp (P.history σ d) 0) (t0 : stamp (P.history τ d) 0) (p q : Bool) :
    (P.stretch σ τ p q d b + P.supportRead σ τ i p q b y -
      P.supportRead σ τ i p q d y).natAbs ≤ P.room σ τ i d b :=
  P.unmarked_front hs ht go go' diff db my dy yb d0 t0 p q

theorem Setup.outer_account (P : Setup G v x l f c)
    (hs : P.live σ) (_hs' : P.live (toggleAt i σ)) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    6 * (P.outerSum fs σ i).natAbs + 6 * (P.outerSum fs τ i).natAbs +
    2 * P.reserves fs σ τ i +
    2 * lineSum (fun a _ => unitOf (P.idle σ τ i a)) (fs.flatMap (P.collarAt i)) ≤ ((fs.flatMap (P.collarAt i)).length : Int) :=
  P.two_account hs ht surface go go' same same' diff

theorem Setup.outer_reserve (P : Setup G v x l f c)
    (hs : P.live σ) (hs' : P.live (toggleAt i σ)) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    6 * (P.outerSum fs σ i).natAbs + 6 * (P.outerSum fs τ i).natAbs +
    2 * P.reserves fs σ τ i ≤ ((fs.flatMap (P.collarAt i)).length : Int) := by
  have h := P.outer_account hs hs' ht surface go go' same same' diff
  have pos : 0 ≤ lineSum (fun a _ => unitOf (P.idle σ τ i a)) (fs.flatMap (P.collarAt i)) :=
    ReturnWalsh.sum_nonneg (fun _ _ => unit_nonneg _)
  omega

/-! 即使根路多次进出 i，也能在一次穿越中把有事件的入口与备用入口接起来。
这一段只要求所有备用入口在单翻时仍被命中。 -/

def Setup.feeds (P : Setup G v x l f c)
    (σ : Bits G v x l c) (i : K G v x l c) (z y : V) :=
  P.owner y = some i ∧ P.start σ y = f C ∧ (cut G v).edge z y ∧
    ∃ b, (cut G v).edge b y ∧ P.acts σ i b

theorem Setup.dual_spare (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live (toggleAt i σ))
    (hit : P.dualHit σ i b) : P.spare σ i b := by
  refine ⟨hit.1,?_⟩
  rintro ⟨d,bd,e⟩
  exact P.ac_disjoint ht hit.2 (P.event_roots hs ht bd e).2

/-- 单翻受阻时，取消冗余的双命中标记不改变任何旧读数。 -/
theorem Setup.keep1_legacy (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (τ : Bits G v x l c) (u y : V) :
    P.keep1 σ τ i u y = if P.reserve σ τ i u then
      if P.alignedAt σ u ∨ P.alignedAt τ u then 0
      else if stamp (P.history σ u) 3 then 4 else 2
    else P.scale1 σ τ i u y := by
  unfold Setup.keep1
  split
  · rfl
  next no =>
    have n : ¬ P.dualHit σ i u := fun k => no (Or.inl (P.dual_spare hs ht k))
    simp [Setup.scale1,Setup.firstLevel,n]

theorem Setup.first_relay (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live (toggleAt i σ))
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (nz : P.outerSum fs σ i ≠ 0)
    (survive : ∀ a w, P.gateAt fs i a w → P.spare σ i a → P.dualHit σ i a) :
    ∃ z w y, P.gateAt fs i z w ∧ P.spare σ i z ∧ P.feeds σ i z y := by
  obtain ⟨b,d,_,edge,ev⟩ := P.outer_event surface nz
  obtain ⟨old,new⟩ := P.event_roots hs ht edge ev
  obtain ⟨a,m,_⟩ := edge.2.2.2
  have mi := P.bc_iff.mpr ⟨a,m⟩
  have ob : P.owner b ≠ some i := fun m => edge.1 (P.owner_tag m).1
  have od : P.owner d ≠ some i := fun m => edge.2.1 (P.owner_tag m).1
  obtain ⟨j,pruned⟩ := P.pruned_ac hs σ (P.finite.2 _ _ edge.2.2.1).1 old.ends
    (i := i) ⟨d,edge.2.2.1,od⟩
  apply byContradiction
  intro none
  let R := fun u => Two (P.start σ) (f A) (f C) u ∧
    (P.owner u ≠ some i → P.outNeighbor i u)
  let lost := fun u => Link (cut G v).edge (P.start (toggleAt i σ)) (f A) (f C) (x s) u
  have on {u} (m : P.owner u = some i) (ac : Two (P.start σ) (f A) (f C) u) :
      P.start σ u = f C := by
    rcases P.start_inside m σ with k|k
    · rcases ac with h|h <;> exact nomatch P.chart.separate (k.symm.trans h)
    · exact k
  have keep {u} (walk : Walk (cut G v).edge R b u) :
      Link (cut G v).edge (P.start σ) (f A) (f C) (x p) u ∧
        ((P.owner u ≠ some i ∧ lost u) ∨
        (P.owner u = some i ∧ ∃ a, (cut G v).edge a u ∧ P.acts σ i a)) := by
    induction walk with
    | start => exact ⟨old,.inl ⟨ob,new⟩⟩
    | @step u z prev adj ok ih =>
      have e := adj.elim id (cut G v).symm
      have reach := ih.1.step adj ok.1
      refine ⟨reach,?_⟩
      rcases ih.2 with ⟨out,right⟩|⟨inside,fromA⟩
      · by_cases mz : P.owner z = some i
        · obtain ⟨w,gate⟩ := P.contact_gate surface links out (prev.ends.2 out) mz e
          refine .inr ⟨mz,u,e,?_⟩
          exact byContradiction fun n => P.ac_disjoint ht (survive u w gate ⟨ih.1,n⟩).2 right
        · exact .inl ⟨mz,right.step adj (by unfold Two; rw [← P.outer_common_color mi σ mz]; exact ok.1)⟩
      · have cu := on inside prev.ends.1
        have out : P.owner z ≠ some i :=
          fun mz => (valid (pin := lanePin x l) P.proper σ).1 u z e (cu.trans (on mz ok.1).symm)
        obtain ⟨w,gate⟩ := P.contact_gate surface links out (ok.2 out) inside ((cut G v).symm e)
        have yes : P.acts σ i z :=
          byContradiction fun n => none ⟨z,w,u,gate,⟨reach,n⟩,inside,cu,(cut G v).symm e,fromA⟩
        obtain ⟨t,zt,k⟩ := yes
        exact .inl ⟨out,(P.event_roots hs ht zt k).2⟩
  obtain ⟨reach,finish⟩ := keep pruned
  rcases finish with ⟨_,right⟩|⟨inside,_⟩
  · exact P.no_common_rim hs ht reach right j rfl
  · exact P.rim_outside i j inside

/-! 入口到内点的边也必须有真实的第三点。时刻 5 的一种表面可能性
会迫使第三点在相距不足三刻的两处同时取 D。 -/

theorem Setup.next_triangle (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (bd : P.collar i b d) (my : P.owner y = some i) (by' : (cut G v).edge b y) :
    ∃ z, (cut G v).edge b z ∧ (cut G v).edge y z := by
  have ne : d ≠ y := fun eq => bd.2.1 (P.owner_tag (eq.symm ▸ my : P.owner d = some i)).1
  obtain ⟨_,z,rfl,_,m⟩ := links b (fun t => t = y) ⟨y,by',rfl⟩ ⟨d,bd.2.2.1,ne⟩
  have f {a b z} (h : CyclicFace fs a b z) :
      (cut G v).edge b z ∧ (cut G v).edge a z ∧ (cut G v).edge a b := by
    rcases h with t|t|t
    · obtain ⟨e,k,r⟩ := surface.1 _ t; exact ⟨k,(cut G v).symm r,e⟩
    · obtain ⟨e,k,r⟩ := surface.1 _ t; exact ⟨e,(cut G v).symm k,r⟩
    · obtain ⟨e,k,r⟩ := surface.1 _ t; exact ⟨r,(cut G v).symm e,k⟩
  rcases m with m|m
  · exact ⟨_,(f m).1,(f m).2.1⟩
  exact ⟨_,(cut G v).symm (f m).1,(f m).2.2⟩

theorem Setup.third_tail (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (my : P.owner y = some i)
    (yz : (cut G v).edge y z) :
    (P.history σ z 0 = B ∨ P.history σ z 0 = C ∨
      stamp (P.history σ z) 8 ∨ stamp (P.history σ z) 9) →
      ((P.history σ z 0 = B ∧ stamp (P.history σ z) 8) ∨
        (P.history σ z 0 = C ∧ stamp (P.history σ z) 9)) := by
  have mz := (P.finite.2 _ _ yz).2
  by_cases t : mask c z = (f B).1
  · exact fun _ => P.seam_ends hs (P.owners_along my yz t) go mz
  have r := P.history_ink hs 0 (by decide) z
  rcases P.ad_two t σ with p|p <;> have q := P.chart.separate (r.trans p) <;>
    simp [q,(P.ad_clock hs t mz).2.1,(P.ad_clock hs t mz).2.2]

theorem forbid_five {b y w : Time → Ink}
    (ob : OpenTime b) (oy : OpenTime y) (ow : OpenTime w)
    (bw : ∀ k, b k ≠ w k) (yw : ∀ k, y k ≠ w k)
    (b3 : stamp b 3) (b7 : stamp b 7)
    (y1 : stamp y 1) (y5 : stamp y 5) (y9 : stamp y 9)
    (tail : (w 0 = B ∨ w 0 = C ∨ stamp w 8 ∨ stamp w 9) →
      ((w 0 = B ∧ stamp w 8) ∨ (w 0 = C ∧ stamp w 9)))
    (b0 : b 0 = A) (y0 : y 0 = C) : False := by
  have k3 : ¬ stamp w 3 := fun g => bw 3 (Eq.trans b3 (Eq.symm g))
  have k5 : ¬ stamp w 5 := fun g => yw 5 (Eq.trans y5 (Eq.symm g))
  have k7 : ¬ stamp w 7 := fun g => bw 7 (Eq.trans b7 (Eq.symm g))
  have y2 := (oy.gap 1 (by decide) y1).1
  have y3 := (oy.gap 1 (by decide) y1).2
  have y4 : ¬ stamp y 4 := fun h => (oy.gap 4 (by decide) h).1 y5
  have y6 := (oy.gap 5 (by decide) y5).1
  have y7 := (oy.gap 5 (by decide) y5).2
  have y8 : ¬ stamp y 8 := fun h => nomatch ((oy 8 (by decide)).1.mpr h).symm.trans y9
  have b2 : ¬ stamp b 2 := fun h => (ob.gap 2 (by decide) h).1 b3
  have b4 := (ob.gap 3 (by decide) b3).1
  have b5 := (ob.gap 3 (by decide) b3).2
  have b6 : ¬ stamp b 6 := fun h => (ob.gap 6 (by decide) h).1 b7
  have r := open_cover oy ow yw 2 (by decide)
  have s := open_cover ob ow bw 4 (by decide)
  have t := open_cover oy ow yw 6 (by decide)
  change (stamp y 2 ∨ stamp y 3 ∨ stamp y 4) ∨ stamp w 2 ∨ stamp w 3 ∨ stamp w 4 at r
  change (stamp b 4 ∨ stamp b 5 ∨ stamp b 6) ∨ stamp w 4 ∨ stamp w 5 ∨ stamp w 6 at s
  change (stamp y 6 ∨ stamp y 7 ∨ stamp y 8) ∨ stamp w 6 ∨ stamp w 7 ∨ stamp w 8 at t
  have g0 := ow.gap 0 (by decide)
  have g2 := ow.gap 2 (by decide)
  have g4 := ow.gap 4 (by decide)
  have g6 := ow.gap 6 (by decide)
  have m : stamp w 8 → stamp w 2 := by
    intro h
    have w0 := (tail (.inr (.inr (.inl h)))).resolve_right (fun e => yw 0 (y0.trans e.1.symm))
    have b1 : ¬ stamp b 1 := fun k => (ob.gap 1 (by decide) k).2 b3
    have baa : b 2 = A := (open_a ob 0 (by decide)).mpr (not_or.mpr
      ⟨by simp [stamp,b0],not_or.mpr ⟨b1,b2⟩⟩)
    exact b_second ow w0.1 (fun e => bw 2 (baa.trans e.symm))
  have root : stamp w 0 ∨ stamp w 8 := by
    by_cases h : stamp w 8
    · exact .inr h
    have x : w 0 ≠ A := fun e => bw 0 (b0.trans e.symm)
    have z : w 0 ≠ C := fun e => yw 0 (y0.trans e.symm)
    left
    have q : w 0 ≠ B := fun k => h ((tail (.inl k)).resolve_right
      (fun e => z e.1)).2
    unfold stamp
    cases e : w 0 <;> grind only
  grind only

end Xinghan.Joint
