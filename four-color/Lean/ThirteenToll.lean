import ThirteenFan

/-! 同一个三角面的初时入口与内项传递。用连续三个时刻的覆盖与稀疏性，
保留第七刻为 D 的 A 端是否在第一刻取 D。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time Clock Avoid recent Stamp Edge)
open Xinghan.ReturnOrder (Frozen)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}

def portProfile (U Y Z : Stamp) (d : Int) : Prop :=
  (¬ Y 1 → d = 0 ∧
    (¬ dimAt U → dimAt Y ∧ (Z 2 ↔ Z 5) ∧ ¬ (dimAt Z ↔ Z 8)) ∧
    (dimAt U → dimAt Y → ¬ dimAt Z ∧ ((Z 2 ↔ Z 5) → (Z 5 ↔ Z 8)))) ∧
  (dimAt U → (d = 2 ↔ dimAt Y ∧ peakAt Z))

set_option maxHeartbeats 6000000 in
theorem port_windows (U Y Z : Stamp)
    (u₀ : U 0) (u₈ : ¬ U 8) (y₇ : Y 7)
    (z₀ : ¬ Z 0) (left : Z 8 → ¬ Z 1 ∧ ¬ Z 9) (right : ¬ Z 8 → Z 9) (early : ¬ Z 8 → Y 1 ∨ Z 1)
    (uGap : ∀ n : Time, n.val < 8 → U n → ¬ U (n+1) ∧ ¬ U (n+2))
    (yGap : ∀ n : Time, n.val < 8 → Y n → ¬ Y (n+1) ∧ ¬ Y (n+2))
    (zGap : ∀ n : Time, n.val < 8 → Z n → ¬ Z (n+1) ∧ ¬ Z (n+2))
    (uy : ∀ t : Time, U t → ¬ Y t) (uz : ∀ t : Time, U t → ¬ Z t)
    (yz : ∀ t : Time, Y t → ¬ Z t)
    (p : ∀ n : Time, n.val < 8 → recent U n ∨ recent Y n)
    (q : ∀ n : Time, n.val < 8 → recent U n ∨ recent Z n)
    (r : ∀ n : Time, n.val < 8 → recent Y n ∨ recent Z n) :
    portProfile U Y Z (passNumber U Z - passNumber Y Z) := by
  have useWindows {T : Time → Prop} (f : ∀ n, n.val < 8 → T n) :
      T 0 ∧ T 1 ∧ T 2 ∧ T 3 ∧ T 4 ∧ T 5 ∧ T 6 ∧ T 7 :=
    ⟨f 0 (by decide),f 1 (by decide),f 2 (by decide),f 3 (by decide),
      f 4 (by decide),f 5 (by decide),f 6 (by decide),f 7 (by decide)⟩
  have uG := useWindows uGap
  have yG := useWindows yGap
  have zG := useWindows zGap
  have uY := useWindows (fun n _ => uy n)
  have uZ := useWindows (fun n _ => uz n)
  have yZ := useWindows (fun n _ => yz n)
  have uYC := useWindows p
  have uZC := useWindows q
  have yZC := useWindows r
  clear useWindows uGap yGap zGap uy uz yz p q r
  simp only [portProfile,passNumber,peakAt,dimAt,unitOf,recent,winPulse,show (0 : Time) + 1 = 1 from rfl,show (0 : Time) + 2 = 2 from rfl,
    show (1 : Time) + 1 = 2 from rfl,show (1 : Time) + 2 = 3 from rfl,
    show (2 : Time) + 1 = 3 from rfl,show (2 : Time) + 2 = 4 from rfl,
    show (3 : Time) + 1 = 4 from rfl,show (3 : Time) + 2 = 5 from rfl,
    show (4 : Time) + 1 = 5 from rfl,show (4 : Time) + 2 = 6 from rfl,
    show (5 : Time) + 1 = 6 from rfl,show (5 : Time) + 2 = 7 from rfl,
    show (6 : Time) + 1 = 7 from rfl,show (6 : Time) + 2 = 8 from rfl,
    show (7 : Time) + 1 = 8 from rfl,show (7 : Time) + 2 = 9 from rfl] at *
  by_cases on : Z 8 <;> grind (branches := 600) -mbtc only

theorem port_profile {u v z : Time → Ink} (cu : Ten.Clock u) (cv : Ten.Clock v)
    (au : Ten.Avoid (stamp u)) (oz : OpenTime z)
    (uv : ∀ t, u t ≠ v t) (uz : ∀ t, u t ≠ z t) (vz : ∀ t, v t ≠ z t)
    (seam : (z 0 = B ∧ stamp z 8) ∨ (z 0 = C ∧ stamp z 9))
    (u0 : stamp u 0) (v7 : stamp v 7) :
    portProfile (stamp u) (stamp v) (stamp z) (passEdge u z - passEdge v z) := by
  have ou : OpenTime u := fun k _ => cu k
  have ov : OpenTime v := fun k _ => cv k
  have z0 : ¬ stamp z 0 := fun h => uz 0 (u0.trans h.symm)
  have left (h : stamp z 8) : ¬ stamp z 1 ∧ ¬ stamp z 9 :=
    ⟨(fun a => nomatch ((oz 0 (by decide)).2.mpr ((seam_bit oz seam).mpr h)).symm.trans a),
      fun a => nomatch ((oz 8 (by decide)).1.mpr h).symm.trans a⟩
  have tail (h : ¬ stamp z 8) := seam.resolve_left (fun m => h m.2)
  have early (h : ¬ stamp z 8) : stamp v 1 ∨ stamp z 1 := by
    apply or_iff_not_imp_left.mpr
    intro n
    have no9 : ¬ stamp v 9 := (cv.sparse 7 v7).2
    have k : v 1 = A := not_not.mp (mt (cv.notA 9).mpr
      (not_or.mpr ⟨no9,not_or.mpr ⟨(cu.pair cv uv).1 0 u0,n⟩⟩))
    have a : z 1 ≠ A := fun e => vz 1 (k.trans e.symm)
    have b : z 1 ≠ B := fun t => z0 ((oz 0 (by decide)).1.mp t)
    have c : z 1 ≠ C := fun t => nomatch (tail h).1.symm.trans ((oz 0 (by decide)).2.mp t)
    unfold stamp
    cases e : z 1 <;> grind only
  rw [pass_number ou oz seam,pass_number ov oz seam]
  exact port_windows (stamp u) (stamp v) (stamp z) u0 au.1 v7 z0 left (fun h => (tail h).2) early
    ou.gap ov.gap oz.gap (fun t a b => uv t (a.trans b.symm))
    (fun t a b => uz t (a.trans b.symm)) (fun t a b => vz t (a.trans b.symm))
    (open_cover ou ov uv) (open_cover ou oz uz) (open_cover ov oz vz)

/-! 当异侧 A 端在起点连到 p，端点周围的面不能随意更换符号。
根命中迫使 B 邻点在时刻二取 D，C 邻点在时刻一取 D。 -/

def equal25 (Y : Stamp) := Y 2 ↔ Y 5

theorem a_second {u : Time → Ink} (cu : Clock u)
    (u0 : ¬ stamp u 0) (u1 : ¬ stamp u 1) (high : dimAt (stamp u)) :
    u 2 = A := by
  have u2 : ¬ stamp u 2 := fun k => high.elim (cu.sparse 2 k).1 (cu.sparse 2 k).2
  exact not_not.mp (mt (cu.notA 0).mpr (not_or.mpr ⟨u0,not_or.mpr ⟨u1,u2⟩⟩))

theorem b_second {z : Time → Ink} (oz : OpenTime z) (b : z 0 = B)
    (n : z 2 ≠ A) : stamp z 2 := by
  have c : z 1 = C := (oz 0 (by decide)).2.mpr b
  have x : z 2 ≠ B := fun t => nomatch c.symm.trans ((oz 1 (by decide)).1.mp t)
  have y : z 2 ≠ C := fun t => nomatch c.symm.trans ((oz 1 (by decide)).2.mp t)
  unfold stamp
  cases h : z 2 <;> grind only

theorem hit_neighbors {u y z : Time → Ink} (cu : Clock u)
    (oy : OpenTime y) (oz : OpenTime z)
    (sy : (y 0 = B ∧ stamp y 8) ∨ (y 0 = C ∧ stamp y 9))
    (sz : (z 0 = B ∧ stamp z 8) ∨ (z 0 = C ∧ stamp z 9))
    (uy : ∀ t, u t ≠ y t) (uz : ∀ t, u t ≠ z t) (yz : ∀ t, y t ≠ z t)
    (u0 : ¬ stamp u 0) (u1 : ¬ stamp u 1) (u7 : stamp u 7)
    (m : dimAt (stamp u)) :
    equal25 (stamp y) ↔ equal25 (stamp z) := by
  have ou : OpenTime u := fun k _ => cu k
  have u2 := a_second cu u0 u1 m
  have diff : stamp y 2 ↔ ¬ stamp z 2 := by
    refine ⟨fun p q => yz 2 (Eq.trans p (Eq.symm q)),fun no => ?_⟩
    have n : z 0 ≠ B := fun b => no (b_second oz b (fun g => uz 2 (u2.trans g.symm)))
    have b : y 0 = B := by have := yz 0; grind only
    exact b_second oy b (fun g => uy 2 (u2.trans g.symm))
  have neq : stamp y 5 → ¬ stamp z 5 := fun p q => yz 5 (Eq.trans p (Eq.symm q))
  have one : stamp y 5 ∨ stamp z 5 := by
    have ua : u 1 = A := by
      have u9 := (cu.sparse 7 u7).2
      exact not_not.mp (mt (cu.notA 9).mpr (not_or.mpr ⟨u9,not_or.mpr ⟨u0,u1⟩⟩))
    have force {r s : Time → Ink} (r8 : stamp r 8) (s0 : s 0 = C) (r2 : stamp r 2)
        (orr : OpenTime r) (oss : OpenTime s) (ur : ∀ k, u k ≠ r k)
        (us : ∀ k, u k ≠ s k) (rs : ∀ k, r k ≠ s k) :
        stamp r 5 ∨ stamp s 5 := by
      have r3 := (orr.gap 2 (by decide) r2).1
      have r4 := (orr.gap 2 (by decide) r2).2
      have u5 : ¬ stamp u 5 := fun k => (cu.sparse 5 k).2 u7
      have u6 : ¬ stamp u 6 := fun k => (cu.sparse 6 k).1 u7
      have ru := open_cover ou orr ur 4 (by decide)
      have rz := open_cover orr oss rs 3 (by decide)
      change (stamp u 4 ∨ stamp u 5 ∨ stamp u 6) ∨ stamp r 4 ∨ stamp r 5 ∨ stamp r 6 at ru
      change (stamp r 3 ∨ stamp r 4 ∨ stamp r 5) ∨ stamp s 3 ∨ stamp s 4 ∨ stamp s 5 at rz
      have r6 : ¬ stamp r 6 := fun h => (orr.gap 6 (by decide) h).2 r8
      have s1 : stamp s 1 := by
        have a : s 1 ≠ A := fun h => us 1 (ua.trans h.symm)
        have b : s 1 ≠ B := fun h => nomatch s0.symm.trans ((oss 0 (by decide)).1.mp h)
        have c : s 1 ≠ C := fun h => nomatch s0.symm.trans ((oss 0 (by decide)).2.mp h)
        unfold stamp
        cases e : s 1 <;> grind only
      have s3 := (oss.gap 1 (by decide) s1).2
      have s4 : stamp u 4 → ¬ stamp s 4 := fun k h => us 4 (Eq.trans k (Eq.symm h))
      grind only
    rcases sy with h|h
    · have z0 : z 0 = C := by have := yz 0; grind only
      exact force h.2 z0 (b_second oy h.1 (fun g => uy 2 (u2.trans g.symm))) oy oz uy uz yz
    have z0 : z 0 = B ∧ stamp z 8 := by have := yz 0; grind only
    exact Or.symm (force z0.2 h.1 (b_second oz z0.1 (fun g => uz 2 (u2.trans g.symm)))
      oz oy uz uy (fun k => Ne.symm (yz k)))
  unfold equal25
  grind only

/-! 外端点在起点连到 p 时，给跨边加一个只读本扇区的整数量。 -/

theorem Setup.paired_peak (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (m : y ∈ l) (no : ¬ dimAt (stamp (P.history σ y)))
    (rev : stamp (P.history σ y) 8 ↔ ¬ stamp (P.history τ y) 8)
    (key : equal25 (stamp (P.history σ y)) →
      (stamp (P.history σ y) 5 ↔ stamp (P.history σ y) 8)) :
    peakAt (stamp (P.history τ y)) ↔ equal25 (stamp (P.history σ y)) := by
  have nt := mt (P.same_dim hs ht m).mpr no
  have q := P.quiet_four hs m
  have w := P.quiet_four ht m
  have e := P.half_hit hs ht m
  have stable (hit : runHit G v x f (P.start σ) 4 y) :
      P.history σ y 5 = P.history τ y 5 := by
    have mark : tag (cut G v).edge (lanePin x l) (P.half σ) y = none :=
      (tag_eq (lanePin x l) (P.hit_four_reach hs hit)).symm.trans
        (tag_pin _ _ (.inr ⟨Seat.r,rfl⟩))
    exact P.chart.separate (((P.five_color_at hs m).trans (P.half_static hs ht mark).symm).trans
      (P.five_color_at ht m).symm)
  have both (hit : runHit G v x f (P.start σ) 4 y) :
      stamp (P.history σ y) 5 ↔ stamp (P.history τ y) 5 := by rw [stamp,stable hit]; rfl
  unfold quietAt winPulse at q w
  unfold dimAt at no nt
  unfold peakAt equal25 at *
  by_cases hit : runHit G v x f (P.start σ) 4 y
  · have b := both hit
    grind only
  grind only

noncomputable def markSign (Y T Z : Stamp) : Int :=
  if dimAt Y ∧ T 7 ∧ equal25 Z then 1 else -1

theorem port_cost {U Y Z V' T W : Stamp} {d e : Int}
    (left : portProfile U Y Z d) (right : allowedPass V' W e)
    (cond : T 7 → portProfile V' T W e) (zero : ¬ T 7 → e = 0)
    (u : dimAt U ↔ dimAt V') (y : dimAt Y ↔ dimAt T)
    (z : dimAt Z ↔ dimAt W) (rev : Z 8 ↔ ¬ W 8)
    (peak : ¬ dimAt Z → (equal25 Z → (Z 5 ↔ Z 8)) → (peakAt W ↔ equal25 Z))
    (hit : ¬ Y 1) :
    (2 * (d + e - unitOf (dimAt U)) - markSign Y T Z).natAbs ≤ 1 := by
  obtain ⟨rfl,low,high⟩ := left.1 hit
  unfold markSign unitOf
  by_cases v : T 7
  · have k := (cond v).2
    by_cases m : dimAt U
    · by_cases n : dimAt Y
      · have p := peak (high m n).1 (high m n).2
        unfold allowedPass at right
        split <;> split <;> grind only
      unfold allowedPass at right
      split <;> split <;> grind only
    have K := low m
    unfold equal25 at *
    unfold allowedPass at right
    split <;> split <;> grind only
  rw [zero v]
  split <;> split <;> grind only

def Setup.port (P : Setup G v x l f c) (σ : Bits G v x l c) (b : V) :=
  ¬ stamp (P.history σ b) 0 ∧ ¬ stamp (P.history σ b) 1 ∧ stamp (P.history σ b) 7

noncomputable def Setup.mark (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (b y : V) : Int :=
  if P.port σ b then markSign (stamp (P.history σ b)) (stamp (P.history τ b))
    (stamp (P.history σ y)) else 0

theorem Setup.mark_stay (P : Setup G v x l f c) (hs : P.live σ) (go : P.out σ i ≠ σ i)
    (τ : Bits G v x l c) (uy : (cut G v).edge u y) (yz : (cut G v).edge y z)
    (zu : (cut G v).edge z u) (off : P.owner u ≠ some i)
    (my : P.owner y = some i) (mz : P.owner z = some i) :
    P.mark σ τ u y = P.mark σ τ u z := by
  have ad : mask c u ≠ (f B).1 := fun h => off (P.owners_along mz zu h)
  obtain ⟨mu,ly⟩ := P.finite.2 _ _ uy
  have lz := (P.finite.2 _ _ zu).1
  by_cases hit : P.port σ u
  · by_cases high : dimAt (stamp (P.history σ u))
    · have e := hit_neighbors (P.ad_clock hs ad mu).1 (P.open_time hs ly) (P.open_time hs lz)
        (P.seam_ends hs my go ly) (P.seam_ends hs mz go lz) (P.time_ne hs uy)
        (P.time_ne hs ((cut G v).symm zu)) (P.time_ne hs yz) hit.1 hit.2.1 hit.2.2 high
      simp only [Setup.mark,markSign,e]
    simp [Setup.mark,markSign,high]
  simp [Setup.mark,hit]

/-! 每次异侧入口都会使其所在的对边少用半个单位。 -/

theorem Setup.mark_profile (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (ab : P.collar i a b)
    (my : P.owner y = some i) (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) (b7 : stamp (P.history σ b) 7) :
    portProfile (stamp (P.history σ a)) (stamp (P.history σ b)) (stamp (P.history σ y))
      (P.oppPass σ a b y) := by
  have off : ¬ P.alignedAt σ a := fun h => (P.collar_pair hs ab).1 7 (h.mp a0) b7
  have m := (P.finite.2 _ _ ya).1
  rw [Setup.oppPass,ite_eq_right off]
  exact port_profile (P.collar_clock hs ab) (P.collar_clock hs (P.collar_symm ab))
    (P.collar_avoid hs ab) (P.open_time hs m) (P.time_ne hs ab.2.2.1)
    (P.time_ne hs ((cut G v).symm ya)) (P.time_ne hs by') (P.seam_ends hs my go m) a0 b7

theorem Setup.pay_port (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) (hit : P.port σ b) :
    (2 * (P.oppPass σ a b y + P.oppPass τ a b y - unitOf (dimAt (stamp (P.history σ a))))
       - P.mark σ τ b y).natAbs ≤ 1 := by
  have t0 : stamp (P.history τ a) 0 := by
    rw [P.initial_d ht,← P.frozen_ad same same' ab.1,← P.initial_d hs]
    exact a0
  obtain ⟨ym,am⟩ := P.finite.2 _ _ ya
  have flip := P.reverse_fan hs ht go go' diff my ym
  have eq := P.same_dim hs ht ym
  unfold fanBit at flip
  rw [seam_bit (P.open_time hs ym) (P.seam_ends hs my go ym),
    seam_bit (P.open_time ht ym) (P.seam_ends ht my go' ym)] at flip
  have rev : stamp (P.history σ y) 8 ↔ ¬ stamp (P.history τ y) 8 := by grind only
  have zero (no : ¬ stamp (P.history τ b) 7) : P.oppPass τ a b y = 0 := by
    have f : P.alignedAt τ b := iff_of_false ((P.collar_pair ht ab).1 0 t0) no
    exact ite_eq_left ((P.align_iff ht ab).mpr f)
  rw [Setup.mark,ite_eq_left hit]
  exact port_cost (P.mark_profile hs go ab my ya by' a0 hit.2.2)
    (P.opp_allow ht go' ab my ya by' t0) (P.mark_profile ht go' ab my ya by' t0)
    zero (P.same_dim hs ht am) (P.same_dim hs ht (P.finite.2 _ _ by').1)
    eq rev (fun no => P.paired_peak hs ht ym no rev) hit.2.1

noncomputable def Setup.portCost (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (a b : V) : Int :=
  2 * unitOf (¬ P.sharedAD σ τ a) - unitOf (P.port σ a) - unitOf (P.port σ b)

theorem Setup.mark_front (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y) (a0 : stamp (P.history σ a) 0) :
    (2 * (P.oppPass σ a b y + P.oppPass τ a b y -
      (P.sharedPot σ τ a - P.sharedPot σ τ b)) - (P.mark σ τ b y - P.mark σ τ a y)).natAbs ≤
      P.portCost σ τ a b := by
  have na : ¬ P.port σ a := fun t => t.1 a0
  have za : unitOf (P.port σ a) = 0 := ite_eq_right na
  have r : P.mark σ τ a y = 0 := ite_eq_right na
  rw [Setup.portCost,za,r]
  by_cases hit : P.port σ b
  · have nb : ¬ P.sharedAD σ τ b := fun h => hit.1 (h.1.mpr hit.2.2)
    have no := mt (P.shared_iff hs ht ab).mp nb
    have one : unitOf (¬ P.sharedAD σ τ a) = 1 := ite_eq_left no
    have pa : P.sharedPot σ τ a = unitOf (dimAt (stamp (P.history σ a))) :=
      ite_eq_right (not_or.mpr ⟨no,not_not.mpr a0⟩)
    have pb : P.sharedPot σ τ b = 0 := ite_eq_left (Or.inr hit.1)
    have k : unitOf (P.port σ b) = 1 := ite_eq_left hit
    rw [one,pa,pb,k,Int.sub_zero,Int.sub_zero]
    have := P.pay_port hs ht go go' same same' diff ab my ya by' a0 hit
    omega
  have bound := P.forward_allow hs ht surface go go' same same' diff nz ab my ya by' a0
  rw [show P.mark σ τ b y = 0 from ite_eq_right hit,
    show unitOf (P.port σ b) = 0 from ite_eq_right hit]
  omega

theorem Setup.mark_any (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y) :
    (2 * (P.oppPass σ a b y + P.oppPass τ a b y -
      (P.sharedPot σ τ a - P.sharedPot σ τ b)) - (P.mark σ τ b y - P.mark σ τ a y)).natAbs ≤
      P.portCost σ τ a b := by
  rcases Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
      (P.collar_avoid hs (P.collar_symm ab)) with a0|b0
  · exact P.mark_front hs ht surface go go' same same' diff nz ab my ya by' a0
  have rev := P.mark_front hs ht surface go go' same same' diff nz (P.collar_symm ab)
    my ((cut G v).symm by') ((cut G v).symm ya) b0
  unfold Setup.portCost Setup.oppPass at rev ⊢
  rw [P.shared_iff hs ht ab,P.align_iff hs ab,P.align_iff ht ab]
  by_cases h : P.alignedAt σ b <;> by_cases k : P.alignedAt τ b <;>
    simp only [h,k,ite_true,ite_false] at rev ⊢ <;> omega

/-! 真实面表上的严格损失。按有向对边起点计一次，合并入边与出边的两个半单位。 -/

noncomputable def Setup.rest (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ τ : Bits G v x l c) (i : K G v x l c) : Int :=
  lineSum (fun a _ => unitOf (¬ P.sharedAD σ τ a)) (fs.flatMap (P.collarAt i))

noncomputable def Setup.ports (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) : Int :=
  lineSum (fun a _ => unitOf (P.port σ a)) (fs.flatMap (P.collarAt i))

theorem Setup.port_budget (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0) :
    4 * (P.innerSum fs σ i true).natAbs + P.ports fs σ i ≤ P.rest fs σ τ i := by
  let sign (p : Bool) (k : Int) := if p then k else -k
  let cross (a b : V) : Int := if P.owner a ≠ some i ∧ P.owner b = some i
    then P.mark σ τ a b else 0
  let R (p : Bool) (a b : V) := sign p
    (2 * (P.bridgeField σ i a b + P.bridgeField τ i a b) + cross a b - cross b a)
  let pot := P.sharedPot σ τ
  let Q (p : Bool) (a b : V) :=
    sign p (2 * (P.sameDet σ a b + P.sameDet τ a b - (pot b - pot a))) - P.portCost σ τ a b
  have le (p : Bool) : lineSum (Q p) (fs.flatMap (P.collarAt i)) ≤ 0 := by
    apply P.charge_le surface i (R p)
    · intro a b
      have := P.bridge_skew σ i a b
      have := P.bridge_skew τ i a b
      unfold R sign
      split <;> omega
    · intro a b oa ob
      simp [R,sign,cross,Setup.bridgeField,oa,ob]
    · intro y a b face ya ab by' my oa ob
      have e := P.mem_collar surface (P.link_edge surface face my oa ob)
      have t := P.mark_any hs ht surface go go' same same' diff nz e my ya by'
      have h := P.pass_parts hs go e my ya by'
      have k := P.pass_parts ht go' e my ya by'
      simp [Q,R,pot,cross,oa,ob,my]
      unfold sign
      split <;> omega
    · intro u y z uy yz zu off my mz
      have h := P.bridge_two hs go uy yz zu off my mz
      have k := P.bridge_two ht go' uy yz zu off my mz
      have t := P.mark_stay hs go τ uy yz zu off my mz
      simp [R,cross,off,my,mz]
      unfold sign
      split <;> omega
  have total (p : Bool) (L : List (Ten.Edge V)) :
      lineSum (Q p) L = sign p (2 * (lineSum (P.sameDet σ) L + lineSum (P.sameDet τ) L -
        lineSum (fun a b => pot b - pot a) L))
        - 2 * lineSum (fun a _ => unitOf (¬ P.sharedAD σ τ a)) L
        + 2 * lineSum (fun a _ => unitOf (P.port σ a)) L
        + lineSum (fun a b => unitOf (P.port σ b) - unitOf (P.port σ a)) L := by
    induction L with
    | nil => simp [lineSum,sign]
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      simp only [line_cons,ih]
      unfold Q sign Setup.portCost
      split <;> omega
  have up := le true
  have down := le false
  rw [total,P.inner_on_collar hs surface go,P.inner_on_collar ht surface go',
    P.collar_gradient hs surface i pot,
    P.collar_gradient hs surface i (fun a => unitOf (P.port σ a))] at up down
  simp only [sign,ite_true,ite_false,Bool.false_eq_true] at up down
  have := P.inner_rigid hs ht surface go go' same same'
  unfold Setup.ports Setup.rest
  omega

theorem Setup.port_strict (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0)
    (gate : P.gateAt fs i a b) (hit : P.port σ a) :
    4 * (P.innerSum fs σ i true).natAbs < P.rest fs σ τ i := by
  have h := P.port_budget hs ht surface go go' same same' diff nz
  unfold Setup.ports at h
  have := (P.flagCount_one (P.port σ) hs surface gate hit).1
  omega

end Xinghan.Joint
