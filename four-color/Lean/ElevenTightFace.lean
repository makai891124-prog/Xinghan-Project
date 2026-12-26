import ElevenTightTurn

/-!
# 第三点的首末读数和中间位
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time Stamp Across)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Ten.Face V)} {u z w y : V}

open Xinghan.Ten (recent Follows)

def checkWindows (U V Y : Stamp) :=
  (Y 0 → ¬ Y 1 ∧ ¬ Y 2) ∧
  (U 0 → ¬ Y 0) ∧
  (V 0 → ¬ Y 0) ∧
  ((U 0 ∨ U 1 ∨ U 2) ∨ Y 0 ∨ Y 1 ∨ Y 2) ∧
  ((V 0 ∨ V 1 ∨ V 2) ∨ Y 0 ∨ Y 1 ∨ Y 2) ∧
  (Y 1 → ¬ Y 2 ∧ ¬ Y 3) ∧
  (U 1 → ¬ Y 1) ∧
  (V 1 → ¬ Y 1) ∧
  ((U 1 ∨ U 2 ∨ U 3) ∨ Y 1 ∨ Y 2 ∨ Y 3) ∧
  ((V 1 ∨ V 2 ∨ V 3) ∨ Y 1 ∨ Y 2 ∨ Y 3) ∧
  (Y 2 → ¬ Y 3 ∧ ¬ Y 4) ∧
  (U 2 → ¬ Y 2) ∧
  (V 2 → ¬ Y 2) ∧
  ((U 2 ∨ U 3 ∨ U 4) ∨ Y 2 ∨ Y 3 ∨ Y 4) ∧
  ((V 2 ∨ V 3 ∨ V 4) ∨ Y 2 ∨ Y 3 ∨ Y 4) ∧
  (Y 3 → ¬ Y 4 ∧ ¬ Y 5) ∧
  (U 3 → ¬ Y 3) ∧
  (V 3 → ¬ Y 3) ∧
  ((U 3 ∨ U 4 ∨ U 5) ∨ Y 3 ∨ Y 4 ∨ Y 5) ∧
  ((V 3 ∨ V 4 ∨ V 5) ∨ Y 3 ∨ Y 4 ∨ Y 5) ∧
  (Y 4 → ¬ Y 5 ∧ ¬ Y 6) ∧
  (U 4 → ¬ Y 4) ∧
  (V 4 → ¬ Y 4) ∧
  ((U 4 ∨ U 5 ∨ U 6) ∨ Y 4 ∨ Y 5 ∨ Y 6) ∧
  ((V 4 ∨ V 5 ∨ V 6) ∨ Y 4 ∨ Y 5 ∨ Y 6) ∧
  (Y 5 → ¬ Y 6 ∧ ¬ Y 7) ∧
  (U 5 → ¬ Y 5) ∧
  (V 5 → ¬ Y 5) ∧
  ((U 5 ∨ U 6 ∨ U 7) ∨ Y 5 ∨ Y 6 ∨ Y 7) ∧
  ((V 5 ∨ V 6 ∨ V 7) ∨ Y 5 ∨ Y 6 ∨ Y 7) ∧
  (Y 6 → ¬ Y 7 ∧ ¬ Y 8) ∧
  (U 6 → ¬ Y 6) ∧
  (V 6 → ¬ Y 6) ∧
  ((U 6 ∨ U 7 ∨ U 8) ∨ Y 6 ∨ Y 7 ∨ Y 8) ∧
  ((V 6 ∨ V 7 ∨ V 8) ∨ Y 6 ∨ Y 7 ∨ Y 8) ∧
  (Y 7 → ¬ Y 8 ∧ ¬ Y 9) ∧
  (U 7 → ¬ Y 7) ∧
  (V 7 → ¬ Y 7) ∧
  ((U 7 ∨ U 8 ∨ U 9) ∨ Y 7 ∨ Y 8 ∨ Y 9) ∧
  ((V 7 ∨ V 8 ∨ V 9) ∨ Y 7 ∨ Y 8 ∨ Y 9)

theorem windows_of_face {U V Y : Stamp}
    (g : ∀ n : Time, n.val < 8 → Y n → ¬ Y (n+1) ∧ ¬ Y (n+2))
    (d : ∀ n, U n → ¬ Y n) (e : ∀ n, V n → ¬ Y n)
    (p : ∀ n : Time, n.val < 8 → recent U n ∨ recent Y n)
    (q : ∀ n : Time, n.val < 8 → recent V n ∨ recent Y n) :
    checkWindows U V Y := by
  unfold checkWindows
  exact ⟨g 0 (by decide),
    d 0,
    e 0,
    p 0 (by decide),
    q 0 (by decide),
    g 1 (by decide),
    d 1,
    e 1,
    p 1 (by decide),
    q 1 (by decide),
    g 2 (by decide),
    d 2,
    e 2,
    p 2 (by decide),
    q 2 (by decide),
    g 3 (by decide),
    d 3,
    e 3,
    p 3 (by decide),
    q 3 (by decide),
    g 4 (by decide),
    d 4,
    e 4,
    p 4 (by decide),
    q 4 (by decide),
    g 5 (by decide),
    d 5,
    e 5,
    p 5 (by decide),
    q 5 (by decide),
    g 6 (by decide),
    d 6,
    e 6,
    p 6 (by decide),
    q 6 (by decide),
    g 7 (by decide),
    d 7,
    e 7,
    p 7 (by decide),
    q 7 (by decide)⟩

theorem Setup.tri_windows (P : Setup G v x l f c) (hs : P.live σ)
    (e : P.collar i a b) (ya : (cut G v).edge y a) (by' : (cut G v).edge b y) :
    checkWindows (stamp (P.history σ a)) (stamp (P.history σ b)) (stamp (P.history σ y)) := by
  have hy := P.open_time hs (P.finite.2 _ _ ya).1
  have ny := P.time_ne hs ((cut G v).symm ya)
  have nz := P.time_ne hs by'
  exact windows_of_face hy.gap (fun n p q => ny n (p.trans q.symm))
    (fun n p q => nz n (p.trans q.symm))
    (fun n m => or_iff_not_imp_left.mpr (hy.fill (P.collar_clock hs e) ny n m))
    (fun n m => or_iff_not_imp_left.mpr (hy.fill (P.collar_clock hs (P.collar_symm e)) nz n m))

def turnsAt (Y : Stamp) (c : Prop) := (c ∧ Y 9 ∧ ¬ Y 8) ∨ (¬ c ∧ Y 8 ∧ ¬ Y 1)

theorem old_read {U V Y : Stamp} {c : Prop} (w : checkWindows U V Y)
    (turn : turnsAt Y c) (one : ¬ U 1 → c → Y 1)
    (p : ((∀ t, U t ↔ t = 1 ∨ t = 7) ∧ (∀ t, V t ↔ t = 0 ∨ t = 4)) ∨
      ((∀ t, U t ↔ t = 3 ∨ t = 7) ∧ (∀ t, V t ↔ t = 0 ∨ t = 6)) ∨
      ((∀ t, U t ↔ t = 1 ∨ t = 4) ∧ (∀ t, V t ↔ t = 0 ∨ t = 7))) :
    (Y 3 ∨ Y 4) ↔ c := by
  unfold turnsAt at turn
  rcases p with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;> simp +decide [checkWindows,u,v] at w one <;> grind only


def staysAt (Y : Stamp) (c : Prop) := (c ∧ Y 8) ∨ (¬ c ∧ Y 9 ∧ ¬ Y 8 ∧ ¬ Y 1)

theorem new_read {U V Y : Stamp} {c : Prop} (w : checkWindows U V Y)
    (one : c → Y 1) (u1 : ¬ U 1) (u3 : ¬ U 3) (u4 : ¬ U 4)
    (pulse : U 2 ↔ U 5) (u67 : U 5 → ¬ U 6 ∧ ¬ U 7)
    (u8 : ¬ U 8) (v3 : V 3) (v4 : ¬ V 4) (v5 : ¬ V 5) (v67 : U 5 → V 7 ∧ ¬ V 6)
    (end' : (turnsAt Y c ∧ U 7) ∨ staysAt Y c) :
    (Y 3 ∨ Y 4) ↔ c := by
  unfold checkWindows at w
  simp only [turnsAt,staysAt] at end'
  by_cases p : U 5 <;> grind (branches := 90) only

theorem Setup.tri_one (P : Setup G v x l f c) (hs : P.live σ)
    (edge : P.collar i a b) (ya : (cut G v).edge y a) (a0 : ¬ stamp (P.history σ a) 0)
    (a1 : ¬ stamp (P.history σ a) 1) (c0 : P.history σ y 0 = C) :
    stamp (P.history σ y) 1 := by
  have t0 := P.open_time hs (P.finite.2 _ _ ya).1 0 (by decide)
  have na := (P.opening hs edge).2 ((P.opening hs edge).1.mpr ⟨a0,a1⟩)
  have ny : P.history σ y 1 ≠ A := fun e => P.hist_ne hs ya 1 (e.trans na.symm)
  have nb : P.history σ y 1 ≠ B := fun k => nomatch c0.symm.trans (t0.1.mp k)
  have nc : P.history σ y 1 ≠ C := fun k => nomatch c0.symm.trans (t0.2.mp k)
  unfold stamp
  cases e : P.history σ y 1 <;> simp_all only [ne_eq,not_true_eq_false]

theorem Setup.tri_ends (P : Setup G v x l f c) (h : P.live σ)
    (own : P.owner y = some i) (m : y ∈ l) :
    if P.out σ i = σ i then staysAt (stamp (P.history σ y)) (P.history σ y 0 = C)
    else turnsAt (stamp (P.history σ y)) (P.history σ y 0 = C) := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch h.1
  have chd := Twin.chart_of_same ch sd
  have old : f (P.history σ y 0) = P.start σ y := P.history_ink h 0 (by decide) _
  let q := Fixed.runRole G v x f (P.half σ) 5 y
  have last : f q = P.last σ y := (ite_eq_left m).symm
  have step : Follows (P.history σ y 9) q :=
    Ten.links (Fixed.role5_step P.wheel hd chd h.2 y 4 (by decide))
  have y1 (p : P.history σ y 0 = B) : ¬ stamp (P.history σ y) 1 :=
    fun n => nomatch ((P.open_time h m 0 (by decide)).2.mpr p).symm.trans n
  have y8 (p : stamp (P.history σ y) 9) : ¬ stamp (P.history σ y) 8 :=
    fun n => nomatch ((P.open_time h m 8 (by decide)).1.mpr n).symm.trans p
  split
  next eq =>
    have fix := not_not.mp (mt (P.turn_iff h own).mp (not_not.mpr eq))
    have c0 : q = P.history σ y 0 := P.chart.separate (last.trans (fix.trans old.symm))
    rcases Fixed.two_in_one_bit (f B) (f C) (P.start σ y)
      (fun n => nomatch P.chart.separate n) P.pair (P.owner_tag own).1 with b|c
    · have k := P.chart.separate (old.trans b)
      have p := step.1.mp (c0.trans k)
      exact .inr ⟨by simp [k],p,y8 p,y1 k⟩
    · have k := P.chart.separate (old.trans c)
      exact .inl ⟨k,(P.open_time h m 8 (by decide)).1.mp (step.2.mp (c0.trans k))⟩
  next ne =>
    rcases P.seam_ends h own ne m with ⟨b,k⟩|⟨c,k⟩
    · exact .inr ⟨by simp [b],k,y1 b⟩
    · exact .inl ⟨c,k,y8 k⟩

def readableFace (U V : Stamp) := ∀ (Y : Stamp) (c : Prop), checkWindows U V Y →
  (¬ U 1 → c → Y 1) → turnsAt Y c → ((Y 3 ∨ Y 4) ↔ c)

theorem Setup.tri_conflict (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (go : P.out σ i ≠ σ i)
    (edge : P.collar i a b) (off : ¬ stamp (P.history σ a) 0)
    (old : readableFace (stamp (P.history σ a)) (stamp (P.history σ b)))
    (new : ∀ (Y : Stamp) (c : Prop),
      checkWindows (stamp (P.history (toggleAt i σ) a)) (stamp (P.history (toggleAt i σ) b)) Y →
      (¬ stamp (P.history (toggleAt i σ) a) 1 → c → Y 1) →
      (if P.out (toggleAt i σ) i = toggleAt i σ i then staysAt Y c else turnsAt Y c) →
      ((Y 3 ∨ Y 4) ↔ c)) : False := by
  obtain ⟨y,my,ya,by'⟩ := edge.2.2.2
  have mem := (P.finite.2 _ _ ya).1
  have mi := P.bc_iff.mpr ⟨y,my⟩
  have src := P.single_source (i := i) (σ := σ) (τ := toggleAt i σ)
    (fun _ n => (ReturnOrder.set_off _ _ n).symm) (by simp [toggleAt,ReturnOrder.set_at])
  have eq : P.start σ a = P.start (toggleAt i σ) a :=
    byContradiction fun n => edge.1 (P.bc_member mi ((src a).mp n))
  have off' : ¬ stamp (P.history (toggleAt i σ) a) 0 :=
    fun n => off ((P.initial_d hs).mpr (eq.trans ((P.initial_d ht).mp n)))
  have ends := P.tri_ends hs my mem
  rw [ite_eq_right go] at ends
  have r := old _ _ (P.tri_windows hs edge ya by') (P.tri_one hs edge ya off) ends
  have s := new _ _ (P.tri_windows ht edge ya by') (P.tri_one ht edge ya off') (P.tri_ends ht my mem)
  rw [← P.fifth_bc hs mem,P.half_mask hs ht,P.fifth_bc ht mem,s] at r
  have ne := (src y).mpr ((tag_mem_iff i y).mp (P.owner_tag my).2)
  have values (ρ) (h : P.live ρ) : P.history ρ y 0 = B ∨ P.history ρ y 0 = C :=
    (Fixed.two_in_one_bit (f B) (f C) (P.start ρ y)
      (fun n => nomatch P.chart.separate n) P.pair (P.owner_tag my).1).imp
        (fun e => P.chart.separate ((P.history_ink h 0 (by decide) y).trans e))
        (fun e => P.chart.separate ((P.history_ink h 0 (by decide) y).trans e))
  have u := values _ hs
  have v := values _ ht
  apply ne
  exact (P.history_ink hs 0 (by decide) y).symm.trans ((congrArg f (show P.history σ y 0 = P.history (toggleAt i σ) y 0 from by grind only)).trans (P.history_ink ht 0 (by decide) y))


theorem Setup.new_seventeen (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (go : P.out σ i ≠ σ i)
    (e : P.collar i u b)
    (hu : ∀ t, stamp (P.history σ u) t ↔ t = 1 ∨ t = 7)
    (hb : ∀ t, stamp (P.history σ b) t ↔ t = 0 ∨ t = 4)
    (b3 : stamp (P.history (toggleAt i σ) b) 3)
    (hit : runHit G v x f (P.start (toggleAt i σ)) 0 u) :
    P.out (toggleAt i σ) i ≠ toggleAt i σ i ∧ P.alignedAt (toggleAt i σ) u := by
  let τ := toggleAt i σ
  have m := (P.finite.2 _ _ e.2.2.1).1
  obtain ⟨u0,u1⟩ := (P.opening ht e).1.mp hit
  have off : ¬ (stamp (P.history σ u) 3 ∨ stamp (P.history σ u) 4) := by rw [hu,hu]; decide
  have miss := off
  rw [P.mid_bit hs e,P.half_mask hs ht,← P.mid_bit ht e] at miss
  obtain ⟨u3,u4⟩ := not_or.mp miss
  obtain ⟨x3,x4⟩ := not_or.mp off
  have pp := (P.corner_hit hs e x3 x4).2.mpr (by rw [hu,hu]; decide)
  have hit' := (P.half_hit hs ht m).mp pp
  have pulse := (P.corner_hit ht e u3 u4).2.mp hit'
  have v67 (h : stamp (P.history τ u) 5) : stamp (P.history τ b) 7 ∧ ¬ stamp (P.history τ b) 6 := by
    have v7 := (Ten.seven_edge (P.collar_pair ht e) (P.collar_avoid ht e)
      (P.collar_avoid ht (P.collar_symm e))).resolve_left ((P.collar_clock ht e).sparse 5 h).2
    exact ⟨v7,fun k => ((P.collar_clock ht (P.collar_symm e)).sparse 6 k).1 v7⟩
  apply byContradiction
  intro no
  refine P.tri_conflict hs ht go e (by rw [hu]; decide)
    (fun _ _ w o k => old_read w k o (.inl ⟨hu,hb⟩)) ?_
  intro Y c w o k
  have vs := (P.collar_clock ht (P.collar_symm e)).sparse 3 b3
  refine new_read w (o u1) u1 u3 u4 pulse ((P.collar_clock ht e).sparse 5)
    (P.collar_avoid ht e).1 b3 vs.1 vs.2 v67 ?_
  split at k
  · exact .inr k
  next notStay =>
    have u7 : stamp (P.history τ u) 7 := byContradiction fun z => no ⟨notStay,iff_of_false u0 z⟩
    exact .inl ⟨k,u7⟩


theorem Setup.switched_event (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (go : P.out σ i ≠ σ i)
    (flip : P.out (toggleAt i σ) i ≠ toggleAt i σ i)
    (e : P.collar i b d) (ev : P.moveEvent σ d b)
    (off : ¬ P.alignedAt σ b) (on' : P.alignedAt (toggleAt i σ) b) : False := by
  obtain ⟨d0,d6,d3,b3⟩ := ev
  have db := P.collar_symm e
  have b0 := (P.collar_pair hs db).1 0 d0
  have b7 : stamp (P.history σ b) 7 := byContradiction fun n => off (iff_of_false b0 n)
  have m := P.across_step hs go db d0 b7
  have d4 : ¬ stamp (P.history σ d) 4 := fun h => (m.left 4 h).2 d6
  have d5 : ¬ stamp (P.history σ d) 5 := fun h => (m.left 5 h).1 d6
  have ds : ∀ t, stamp (P.history σ d) t ↔ t = 0 ∨ t = 6 := by
    intro t
    simpa [d3,d4,d5,d6] using Ten.zero_shape m.left m.lu m.zero m.off7 t
  have lost := (P.lost_opening hs ht e b3 d6 d0).2
  have n3 : stamp (P.history (toggleAt i σ) b) 3 ∨ stamp (P.history (toggleAt i σ) b) 4 :=
    (P.mid_bit ht e).mpr (by rw [← P.half_mask hs ht]; exact (P.mid_bit hs e).mp (.inl b3))
  have nd : ¬ (stamp (P.history (toggleAt i σ) d) 3 ∨ stamp (P.history (toggleAt i σ) d) 4) :=
    mt (P.mid_bit ht db).mp (by rw [← P.half_mask hs ht]; exact mt (P.mid_bit hs db).mpr (not_or.mpr ⟨d3,d4⟩))
  have nw := (P.collar_clock ht e).sparse
  have nt := (P.collar_clock ht db).sparse
  have s0 : ¬ stamp (P.history (toggleAt i σ) b) 0 := by
    intro h
    obtain ⟨y,my,_⟩ := e.2.2.2
    have mi := P.bc_iff.mpr ⟨y,my⟩
    have f0 : P.start σ b = P.start (toggleAt i σ) b := by
      exact byContradiction fun n => e.1 (P.bc_member mi ((P.single_source (i := i)
        (fun _ n => (ReturnOrder.set_off _ _ n).symm) (by simp [ReturnOrder.set_at]) b).mp n))
    exact b0 ((P.initial_d hs).mpr (f0.trans ((P.initial_d ht).mp h)))
  have s7 := mt on'.mpr s0
  have s1 : stamp (P.history (toggleAt i σ) b) 1 :=
    byContradiction fun n => lost ((P.opening ht e).1.mpr ⟨s0,n⟩)
  have s3 : ¬ stamp (P.history (toggleAt i σ) b) 3 := (nw 1 s1).2
  have s2 : ¬ stamp (P.history (toggleAt i σ) b) 2 := (nw 1 s1).1
  have s4 := n3.resolve_left s3
  have s5 : ¬ stamp (P.history (toggleAt i σ) b) 5 := (nw 4 s4).1
  have s6 : ¬ stamp (P.history (toggleAt i σ) b) 6 := (nw 4 s4).2
  have t0 := (Ten.zero_edge (P.collar_pair ht e) (P.collar_avoid ht e) (P.collar_avoid ht db)).resolve_left s0
  have t7 := (Ten.seven_edge (P.collar_pair ht e) (P.collar_avoid ht e) (P.collar_avoid ht db)).resolve_left s7
  obtain ⟨t3,t4⟩ := not_or.mp nd
  have t1 : ¬ stamp (P.history (toggleAt i σ) d) 1 := (nt 0 t0).1
  have t2 : ¬ stamp (P.history (toggleAt i σ) d) 2 := (nt 0 t0).2
  have t5 : ¬ stamp (P.history (toggleAt i σ) d) 5 := fun w => (nt 5 w).2 t7
  have t6 : ¬ stamp (P.history (toggleAt i σ) d) 6 := fun w => (nt 6 w).1 t7
  obtain ⟨s8,s9⟩ := P.collar_avoid ht e
  obtain ⟨t8,t9⟩ := P.collar_avoid ht db
  refine P.tri_conflict hs ht go e b0
    (fun _ _ w o k => old_read w k o (.inr (.inl ⟨m.only_three b3,ds⟩))) ?_
  intro Y c w o k
  rw [ite_eq_right flip] at k
  unfold checkWindows at w
  simp [s0,s1,s2,s3,s4,s5,s6,s7,t0,t1,t2,t3,t4,t5,t6,t7,s8,s9,t8,t9] at w
  unfold turnsAt at k
  grind only


/-- 不同起点的面可以改色，不能把 17 门变为新入口。 -/
theorem Setup.seventeen_closed (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (op : P.opposed fs σ i)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8)
    (gate : P.gateAt fs i y w) (mark : stamp (P.history σ y) 1)
    (low : ¬ stamp (P.history σ y) 4) :
    ¬ runHit G v x f (P.start (toggleAt i σ)) 0 y := by
  intro hit
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  obtain ⟨u,a,b,ua,ub,hu,ha,hb,b3⟩ := P.oct_turn hs ht surface links op nz small
  have bu := (P.opposed_gate hs surface op ub.symm).1
  have b0 := (hb 0).mpr (.inl rfl)
  have b4 := (hb 4).mpr (.inr rfl)
  have nb : ¬ stamp (P.history σ b) 3 := by rw [hb]; decide
  have u1 := (hu 1).mpr (.inl rfl)
  have u4 : ¬ stamp (P.history σ u) 4 := by rw [hu]; decide
  have k := (P.missed_levels hs (P.collar_symm bu)).2.1.mpr ⟨u1,u4⟩
  have g : P.heightSix σ i b = 4 := by simp [Setup.heightSix,sixLevel,b0,nb,b4]
  have ky := (P.missed_levels hs (P.opposed_gate hs surface op gate).1).2.1.mpr ⟨mark,low⟩
  have one := (P.two_missed hs ht surface links op nz small).2
  have eq := P.level_unique hs surface one ub k _ _ gate ky
  subst y
  obtain ⟨flip,on'⟩ := P.new_seventeen hs ht go (P.collar_symm bu) hu hb b3 hit
  obtain ⟨n,t,c,_⟩ := P.oct_single hs ht surface links op nz small
  have tight : 6 * (P.net fs σ i / 10).natAbs + 2 * P.dualCount fs σ i =
      ((fs.flatMap (P.collarAt i)).length : Int) := by omega
  let ψ z := if P.alignedAt (toggleAt i σ) z then
    (if 0 < P.net fs σ i then P.heightSix σ i z else -P.heightSix σ i z) else 0
  have same {d e} (r : P.collar i d e) :
      P.alignedAt (toggleAt i σ) d → P.alignedAt (toggleAt i σ) e :=
    ad_sync_edge (P.collar_pair ht r) (P.collar_avoid ht r)
      (P.collar_avoid ht (P.collar_symm r))
  have mono : ∀ r z, (r,z) ∈ fs.flatMap (P.collarAt i) → ψ r ≤ ψ z := by
    intro r z m
    obtain ⟨e,off⟩ := P.opposed_gate hs surface op (.inl m)
    by_cases al : P.alignedAt (toggleAt i σ) r
    · have az := same e al
      have off' := (P.opposed_gate hs surface op (u := z) (.inr m)).2
      have left : ¬ P.moveEvent σ z r := fun h => P.switched_event hs ht go flip e h off al
      have right : ¬ P.moveEvent σ r z := fun h => P.switched_event hs ht go flip (P.collar_symm e) h off' az
      have zero : P.flow σ r z = 0 := by simp [Setup.flow,unitOf,left,right]
      have sat := P.six_saturation hs ht surface op nz tight m
      have h := P.jumpSix_bound hs ht go surface op m
      have j : P.jumpSix σ i r z = P.heightSix σ i z - P.heightSix σ i r := by
        simp [Setup.jumpSix,zero,Setup.heightSix]
      simp only [ψ,al,az,ite_true]
      split <;> omega
    · simp [ψ,al,mt (same (P.collar_symm e)) al]
  have q : ψ u = ψ b := by
    rcases ub with m|m
    · exact nonnegative_edge mono (P.collar_gradient hs surface i ψ) m
    · exact (nonnegative_edge mono (P.collar_gradient hs surface i ψ) m).symm
  have ab := same (P.collar_symm bu) on'
  simp only [ψ,on',ab,ite_true,k,g] at q
  split at q <;> omega

end Xinghan.Joint
