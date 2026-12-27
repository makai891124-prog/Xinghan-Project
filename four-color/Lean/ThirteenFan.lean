import ThirteenBasis

/-!
# 半程分组在相邻两张面上的传递

把初色与第五时刻的分组放在同一位上读。若外点的 H 标记为一，
固定外点而沿一条内边换邻点时，这一位不变。
-/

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

def fanBit (y : Time → Ink) := y 0 = B ↔ dimAt (stamp y)

theorem end_gap {y : Time → Ink} (oy : OpenTime y)
    (seam : (y 0 = B ∧ stamp y 8) ∨ (y 0 = C ∧ stamp y 9)) :
    ¬ stamp y 7 ∧ (stamp y 8 → ¬ stamp y 6) ∧ ¬ stamp y 0 := by
  have gap := oy.gap 7 (by decide)
  refine ⟨fun k => seam.elim (fun h => (gap k).1 h.2) (fun h => (gap k).2 h.2),
    fun w m => (oy.gap 6 (by decide) m).2 w,?_⟩
  rcases seam with h|h <;> simp [stamp,h.1]

theorem seam_dim_exclusive {y z : Time → Ink} (oy : OpenTime y) (oz : OpenTime z)
    (sy : (y 0 = B ∧ stamp y 8) ∨ (y 0 = C ∧ stamp y 9))
    (sz : (z 0 = B ∧ stamp z 8) ∨ (z 0 = C ∧ stamp z 9))
    (ne : ∀ k, y k ≠ z k) (dy : dimAt (stamp y)) : ¬ dimAt (stamp z) := by
  intro dz
  have no {u : Time → Ink} (o : OpenTime u)
      (s : (u 0 = B ∧ stamp u 8) ∨ (u 0 = C ∧ stamp u 9))
      (d : dimAt (stamp u)) : ¬ stamp u 5 ∧ ¬ stamp u 7 :=
    ⟨d.elim (fun k => (o.gap 3 (by decide) k).2) (fun k => (o.gap 4 (by decide) k).1),
      (end_gap o s).1⟩
  obtain ⟨y5,y7⟩ := no oy sy dy
  obtain ⟨z5,z7⟩ := no oz sz dz
  have either : stamp y 8 ∨ stamp z 8 := by
    rw [← seam_bit oy sy,← seam_bit oz sz]
    have := ne 0
    grind only
  have cover := open_cover oy oz ne 5 (by decide)
  change (stamp y 5 ∨ stamp y 6 ∨ stamp y 7) ∨ stamp z 5 ∨ stamp z 6 ∨ stamp z 7 at cover
  have y4 : stamp y 4 → ¬ stamp y 6 := fun h => (oy.gap 4 (by decide) h).2
  have z4 : stamp z 4 → ¬ stamp z 6 := fun h => (oz.gap 4 (by decide) h).2
  have y8 := (end_gap oy sy).2.1
  have z8 := (end_gap oz sz).2.1
  have y3 : stamp y 3 → ¬ stamp z 3 := fun a b => ne 3 (Eq.trans a (Eq.symm b))
  have sparse {u : Time → Ink} (o : OpenTime u)
      (s : (u 0 = B ∧ stamp u 8) ∨ (u 0 = C ∧ stamp u 9))
      (d : dimAt (stamp u)) :
      ¬ stamp u 0 ∧ ¬ stamp u 2 ∧ (stamp u 1 → stamp u 4 ∧ ¬ stamp u 8) := by
    refine ⟨(end_gap o s).2.2,fun h => d.elim (o.gap 2 (by decide) h).1
      (o.gap 2 (by decide) h).2,fun h => ⟨d.resolve_left (o.gap 1 (by decide) h).2,?_⟩⟩
    exact fun b => nomatch ((o 0 (by decide)).2.mpr ((seam_bit o s).mpr b)).symm.trans h
  have ⟨a,b,c'⟩ := sparse oy sy dy
  have ⟨d,e,g⟩ := sparse oz sz dz
  have early := open_cover oy oz ne 0 (by decide)
  change (stamp y 0 ∨ stamp y 1 ∨ stamp y 2) ∨ stamp z 0 ∨ stamp z 1 ∨ stamp z 2 at early
  unfold dimAt at dy dz
  grind only

def hinge (u : Stamp) : Prop := ¬ u 3 ∧ ¬ u 4 ∧ ¬ (u 2 ↔ u 5)

theorem hinge_split {u y z : Time → Ink} (ou : OpenTime u) (oy : OpenTime y) (oz : OpenTime z)
    (sy : (y 0 = B ∧ stamp y 8) ∨ (y 0 = C ∧ stamp y 9))
    (sz : (z 0 = B ∧ stamp z 8) ∨ (z 0 = C ∧ stamp z 9))
    (uy : ∀ k, u k ≠ y k) (uz : ∀ k, u k ≠ z k) (yz : ∀ k, y k ≠ z k)
    (hit : hinge (stamp u)) : dimAt (stamp y) ↔ ¬ dimAt (stamp z) := by
  refine ⟨seam_dim_exclusive oy oz sy sz yz,?_⟩
  intro nz
  apply byContradiction
  intro ny
  obtain ⟨u3,u4,m⟩ := hit
  have force {w : Time → Ink} (ow : OpenTime w)
      (uw : ∀ k, u k ≠ w k) (no : ¬ dimAt (stamp w)) :
      (¬ stamp u 2 → stamp w 2) ∧ (¬ stamp u 5 → stamp w 5) := by
    have e := open_cover ou ow uw 2 (by decide)
    have f := open_cover ou ow uw 3 (by decide)
    change (stamp u 2 ∨ stamp u 3 ∨ stamp u 4) ∨ stamp w 2 ∨ stamp w 3 ∨ stamp w 4 at e
    change (stamp u 3 ∨ stamp u 4 ∨ stamp u 5) ∨ stamp w 3 ∨ stamp w 4 ∨ stamp w 5 at f
    unfold dimAt at no
    grind only
  have r := force oy uy ny
  have t := force oz uz nz
  by_cases e : stamp u 2
  · have n : ¬ stamp u 5 := fun a => m (iff_of_true e a)
    exact yz 5 (Eq.trans (r.2 n) (Eq.symm (t.2 n)))
  · exact yz 2 (Eq.trans (r.1 e) (Eq.symm (t.1 e)))

theorem Setup.hinge_iff (P : Setup G v x l f c) (hs : P.live σ) (m : u ∈ l) :
    P.syncH σ u = 1 ↔ hinge (stamp (P.history σ u)) := by
  unfold Setup.syncH
  have q := P.quiet_four hs m
  have d := P.fifth_bc hs m
  unfold quietAt winPulse at q
  unfold hinge
  split <;> grind only

theorem Setup.hinge_fan (P : Setup G v x l f c) (hs : P.live σ) (go : P.out σ i ≠ σ i)
    (uy : (cut G v).edge u y) (yz : (cut G v).edge y z) (zu : (cut G v).edge z u)
    (my : P.owner y = some i) (mz : P.owner z = some i)
    (hit : P.syncH σ u = 1) :
    fanBit (P.history σ y) ↔ fanBit (P.history σ z) := by
  obtain ⟨mu,ly⟩ := P.finite.2 _ _ uy
  have lz := (P.finite.2 _ _ zu).1
  have sy := P.seam_ends hs my go ly
  have sz := P.seam_ends hs mz go lz
  have d := hinge_split (P.open_time hs mu) (P.open_time hs ly) (P.open_time hs lz)
    sy sz (P.time_ne hs uy) (P.time_ne hs ((cut G v).symm zu)) (P.time_ne hs yz)
    ((P.hinge_iff hs mu).mp hit)
  have := P.time_ne hs yz 0
  unfold fanBit
  grind only

/-! 在 H 标记的外端点上，扇内方向位决定两份起点中哪一份能读出对端的第四刻。 -/

theorem hinge_read {d u y : Time → Ink}
    (cd : Clock d) (cu : Clock u) (au : Avoid (stamp u)) (oy : OpenTime y)
    (sy : (y 0 = B ∧ stamp y 8) ∨ (y 0 = C ∧ stamp y 9))
    (du : ∀ t, d t ≠ u t) (dy : ∀ t, d t ≠ y t) (uy : ∀ t, u t ≠ y t)
    (d0 : stamp d 0) (d7 : stamp d 7) (hit : hinge (stamp u))
    (read : ¬ fanBit y) : stamp d 4 ↔ stamp u 5 := by
  have od : OpenTime d := fun n _ => cd n
  have ou : OpenTime u := fun n _ => cu n
  obtain ⟨u3,u4,h⟩ := hit
  have u0 := (cd.pair cu du).1 0 d0
  have u7 := (cd.pair cu du).1 7 d7
  obtain ⟨y7,y86,y0⟩ := end_gap oy sy
  have d1 := (cd.sparse 0 d0).1
  have d2 := (cd.sparse 0 d0).2
  have d5 : ¬ stamp d 5 := fun k => (cd.sparse 5 k).2 d7
  have d6 : ¬ stamp d 6 := fun k => (cd.sparse 6 k).1 d7
  have E := open_cover od oy dy 1 (by decide)
  have F := open_cover od oy dy 4 (by decide)
  have H := open_cover ou oy uy 6 (by decide)
  have J := (cd.pair cu du).2 2
  change (stamp d 1 ∨ stamp d 2 ∨ stamp d 3) ∨ stamp y 1 ∨ stamp y 2 ∨ stamp y 3 at E
  change (stamp d 4 ∨ stamp d 5 ∨ stamp d 6) ∨ stamp y 4 ∨ stamp y 5 ∨ stamp y 6 at F
  change (stamp u 6 ∨ stamp u 7 ∨ stamp u 8) ∨ stamp y 6 ∨ stamp y 7 ∨ stamp y 8 at H
  change (stamp d 2 ∨ stamp d 3 ∨ stamp d 4) ∨ stamp u 2 ∨ stamp u 3 ∨ stamp u 4 at J
  have y2 : stamp u 2 → ¬ stamp y 2 := fun a b => uy 2 (Eq.trans a (Eq.symm b))
  have y5 : stamp u 5 → ¬ stamp y 5 := fun a b => uy 5 (Eq.trans a (Eq.symm b))
  have d3 : stamp y 3 → ¬ stamp d 3 := fun a b => dy 3 (Eq.trans b (Eq.symm a))
  have d4 : stamp y 4 → ¬ stamp d 4 := fun a b => dy 4 (Eq.trans b (Eq.symm a))
  have n34 : stamp d 3 → ¬ stamp d 4 := fun a => (cd.sparse 3 a).1
  unfold fanBit dimAt at read
  rcases sy with ⟨b,w⟩|⟨c',w⟩
  · have y1 : ¬ stamp y 1 := fun h => nomatch ((oy 0 (by decide)).2.mpr b).symm.trans h
    have y6 := y86 w
    grind only
  · have n1 : stamp u 2 → stamp y 1 := by
      intro m
      have no1 : ¬ stamp u 1 := fun k => (cu.sparse 1 k).1 m
      have k : u 1 = A := not_not.mp (mt (cu.notA 9).mpr
        (not_or.mpr ⟨au.2,not_or.mpr ⟨u0,no1⟩⟩))
      have a : y 1 ≠ A := fun g => uy 1 (k.trans g.symm)
      have b : y 1 ≠ B := fun g => y0 ((oy 0 (by decide)).1.mp g)
      have n : y 1 ≠ C := fun g => nomatch c'.symm.trans ((oy 0 (by decide)).2.mp g)
      unfold stamp
      cases e : y 1 <;> grind only
    have y13 : stamp y 1 → ¬ stamp y 3 := fun h => (oy.gap 1 (by decide) h).2
    have y46 : stamp y 4 → ¬ stamp y 6 := fun h => (oy.gap 4 (by decide) h).2
    have y8 : ¬ stamp y 8 := fun h => nomatch ((oy 8 (by decide)).1.mpr h).symm.trans w
    have u56 : stamp u 5 → ¬ stamp u 6 := fun h => (cu.sparse 5 h).1
    have u8 := au.1
    grind only

theorem Setup.read_det_bit (P : Setup G v x l f c) (hs : P.live σ) (go : P.out σ i ≠ σ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (on' : P.alignedAt σ a) (a0 : stamp (P.history σ a) 0) (hb : P.syncH σ b = 1)
    (read : ¬ fanBit (P.history σ y)) :
    stamp (P.history σ a) 4 ↔ stamp (P.history σ b) 5 := by
  obtain ⟨mb,ly⟩ := P.finite.2 _ _ by'
  exact hinge_read (P.collar_clock hs ab) (P.collar_clock hs (P.collar_symm ab))
    (P.collar_avoid hs (P.collar_symm ab)) (P.open_time hs ly) (P.seam_ends hs my go ly)
    (P.time_ne hs ab.2.2.1) (P.time_ne hs ((cut G v).symm ya)) (P.time_ne hs by')
    a0 (on'.mp a0) ((P.hinge_iff hs mb).mp hb) read

theorem Setup.reverse_fan (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (diff : σ i ≠ τ i) (my : P.owner y = some i) (ly : y ∈ l) :
    fanBit (P.history σ y) ↔ ¬ fanBit (P.history τ y) := by
  have neq : P.start σ y ≠ P.start τ y := mt (P.bit_eq (P.owner_tag my).2).mp diff
  have ne : P.history σ y 0 ≠ P.history τ y 0 := by
    intro h
    exact neq ((P.history_ink hs 0 (by decide) y).symm.trans
      ((congrArg f h).trans (P.history_ink ht 0 (by decide) y)))
  have f₁ := P.seam_ends hs my go ly
  have f₂ := P.seam_ends ht my go' ly
  have d := P.same_dim hs ht ly
  unfold fanBit
  grind only

theorem Setup.equal_H (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ) (m : b ∈ l) :
    P.syncH σ b = P.syncH τ b := by
  simp only [Setup.syncH,P.half_mask hs ht,P.half_hit hs ht m]

theorem Setup.det_forward (P : Setup G v x l f c) (hs : P.live σ)
    (ab : P.collar i a b) (on' : P.alignedAt σ a) (a0 : stamp (P.history σ a) 0) :
    P.sameDet σ a b = unitOf (stamp (P.history σ a) 4) * P.syncH σ b := by
  simp only [Setup.sameDet,on',ite_true,Setup.syncDet,
    P.syncH_zero hs ab a0 (on'.mp a0),P.syncX_four hs ab a0,unitOf,Int.mul_zero,Int.sub_zero]

theorem Setup.det_off_both (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (ab : P.collar i a b) (n : ¬ P.sharedAD σ τ a) :
    P.sameDet σ a b = 0 ∧ P.sameDet τ a b = 0 := by
  have ba := P.collar_symm ab
  have sn := P.align_iff (all σ) ab
  have tn := P.align_iff (all τ) ab
  by_cases s : P.alignedAt σ a
  · have t : ¬ P.alignedAt τ a := fun h => n ⟨s,h⟩
    simp [Setup.sameDet,Setup.syncDet,s,t,P.common_H all ab s t,
      P.common_H all ba (sn.mp s) (mt tn.mpr t)]
  by_cases t : P.alignedAt τ a
  · simp [Setup.sameDet,Setup.syncDet,s,t,P.common_H all ab t s,
      P.common_H all ba (tn.mp t) (mt sn.mpr s)]
  simp [Setup.sameDet,s,t]

/-! 允许给跨边赋值。围绕同一个外点经过相邻内点时，跨边读数保持不变。
按三角面消去内边，顶点重复或扇区复用均保留原重数。 -/

theorem Setup.incidence_bound (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (i : K G v x l c)
    (T Q cost : V → V → Int)
    (stay : ∀ u y z, (cut G v).edge u y → (cut G v).edge y z → (cut G v).edge z u →
      P.owner u ≠ some i → P.owner y = some i → P.owner z = some i → T u y = T u z)
    (edge : ∀ a b y, P.collar i a b → P.owner y = some i →
      (cut G v).edge y a → (cut G v).edge b y → (Q a b + T b y - T a y).natAbs ≤ cost a b) :
    (lineSum Q (fs.flatMap (P.collarAt i))).natAbs ≤ lineSum cost (fs.flatMap (P.collarAt i)) := by
  let R (p : Bool) (a b : V) : Int :=
    if P.owner a = some i then
      if P.owner b = some i then 0 else -orient p (T b a)
    else if P.owner b = some i then orient p (T a b) else 0
  have bound (p : Bool) :
      lineSum (fun a b => orient p (Q a b) - cost a b) (fs.flatMap (P.collarAt i)) ≤ 0 := by
    apply P.charge_le surface i (R p)
    · intro a b
      by_cases h : P.owner a = some i <;> by_cases k : P.owner b = some i <;> simp [R,h,k]
    · intro a b oa ob
      simp [R,oa,ob]
    · intro y a b face ya _ by' my oa ob
      have h := edge a b y (P.mem_collar surface (P.link_edge surface face my oa ob)) my ya by'
      simp only [R,my,oa,ob,ite_true,ite_false]
      cases p <;> simp only [orient,Bool.false_eq_true,ite_true,ite_false] <;> omega
    · intro u y z uy yz zu ou my mz
      simp [R,ou,my,mz,stay u y z uy yz zu ou my mz]
  have total (p : Bool) (E : List (Edge V)) :
      lineSum (fun a b => orient p (Q a b) - cost a b) E =
        orient p (lineSum Q E) - lineSum cost E := by
    induction E with
    | nil => simp [lineSum,orient]
    | cons e E ih =>
      obtain ⟨a,b⟩ := e
      simp only [line_cons,ih]
      unfold orient
      split <;> omega
  have h := bound true
  have k := bound false
  rw [total] at h k
  simp only [orient,Bool.false_eq_true,ite_true,ite_false] at h k
  omega

noncomputable def Setup.fanRead (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (b y : V) : Int :=
  if P.sharedAD σ τ b ∧ P.syncH σ b = 1 then
    -1 - 2 * (if fanBit (P.history σ y) then unitOf (stamp (P.history τ b) 5)
      else unitOf (stamp (P.history σ b) 5))
  else 0

noncomputable def Setup.fanPot (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (a : V) : Int :=
  if P.sharedAD σ τ a then
    if stamp (P.history σ a) 0 then
      1 - unitOf (stamp (P.history σ a) 4) - unitOf (stamp (P.history τ a) 4)
    else P.syncH σ a
  else 0

noncomputable def Setup.fanWeight (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (a b : V) : Int :=
  3 * (P.sameDet σ a b + P.sameDet τ a b) - (P.fanPot σ τ b - P.fanPot σ τ a)

theorem Setup.fan_stay (P : Setup G v x l f c) (hs : P.live σ) (go : P.out σ i ≠ σ i)
    (τ : Bits G v x l c) (uy : (cut G v).edge u y) (yz : (cut G v).edge y z)
    (zu : (cut G v).edge z u) (my : P.owner y = some i) (mz : P.owner z = some i) :
    P.fanRead σ τ u y = P.fanRead σ τ u z := by
  by_cases hit : P.syncH σ u = 1
  · simp only [Setup.fanRead,P.hinge_fan hs go uy yz zu my mz hit]
  simp [Setup.fanRead,hit]

/-! 共同同侧的每项，在扣除顶点势差并加入跨边修正后，至多承担一个单位。 -/

theorem unit_bounds (p : Prop) : 0 ≤ unitOf p ∧ unitOf p ≤ 1 := by
  unfold unitOf
  split <;> omega

theorem Setup.fan_front (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (on' : P.sharedAD σ τ a) (a0 : stamp (P.history σ a) 0) :
    (P.fanWeight σ τ a b + P.fanRead σ τ b y - P.fanRead σ τ a y).natAbs ≤ 1 := by
  have t0 : stamp (P.history τ a) 0 := by
    rw [P.initial_d ht,← P.frozen_ad same same' ab.1,← P.initial_d hs]
    exact a0
  have b0 := (P.collar_pair hs ab).1 0 a0
  have onb := (P.shared_iff hs ht ab).mp on'
  have e := P.equal_H hs ht (P.finite.2 _ _ by').1
  have a1 : P.syncH σ a ≠ 1 := by rw [P.syncH_zero hs ab a0 (on'.1.mp a0)]; decide
  have l := unit_bounds (stamp (P.history σ a) 4)
  have r := unit_bounds (stamp (P.history τ a) 4)
  simp only [Setup.fanWeight,P.det_forward hs ab on'.1 a0,P.det_forward ht ab on'.2 t0,
    Setup.fanPot,Setup.fanRead,on',onb,a0,b0,← e,a1,ite_true,ite_false,true_and]
  by_cases h : P.syncH σ b = 1
  · by_cases w : fanBit (P.history σ y)
    · have n := (P.reverse_fan hs ht go go' diff my (P.finite.2 _ _ ya).1).mp w
      have k := P.read_det_bit ht go' ab my ya by' on'.2 t0 (e ▸ h) n
      simp only [h,w,ite_true,k] at r ⊢
      omega
    · have k := P.read_det_bit hs go ab my ya by' on'.1 a0 h w
      simp only [h,w,ite_true,ite_false,k] at l ⊢
      omega
  have off : P.syncH σ b = 0 := by unfold Setup.syncH at *; split <;> grind only
  simp only [off,Int.mul_zero]
  omega

theorem Setup.fan_reverse (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (ab : P.collar i a b) :
    P.fanWeight σ τ a b = -P.fanWeight σ τ b a := by
  have skew {ξ} (live : P.live ξ) : P.sameDet ξ a b = -P.sameDet ξ b a := by
    simp only [Setup.sameDet,P.align_iff live ab,Setup.syncDet]
    split <;> omega
  unfold Setup.fanWeight
  rw [skew hs,skew ht]
  omega

theorem Setup.fan_unit (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y) :
    (P.fanWeight σ τ a b + P.fanRead σ τ b y - P.fanRead σ τ a y).natAbs ≤
      unitOf (P.sharedAD σ τ a) := by
  have hs := all σ
  have ht := all τ
  have eq := P.shared_iff hs ht ab
  by_cases s : P.sharedAD σ τ a
  · rw [show unitOf (P.sharedAD σ τ a) = 1 by simp [unitOf,s]]
    rcases P.coincide hs ab s.1 with h|h
    · have := P.fan_front hs ht go go' same same' diff ab my ya by' s h.1
      omega
    have rev := P.fan_front hs ht go go' same same' diff (P.collar_symm ab)
      my ((cut G v).symm by') ((cut G v).symm ya) (eq.mp s) h.1
    rw [P.fan_reverse hs ht ab]
    omega
  obtain ⟨m,n⟩ := P.det_off_both all ab s
  simp [Setup.fanWeight,Setup.fanPot,Setup.fanRead,m,n,s,mt eq.mpr s,unitOf]

/-! 同一分量两份起点上的整数下界。先单独保留非共同同侧的项数。 -/

theorem Setup.fan_total (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    12 * (P.innerSum fs σ i true).natAbs +
      lineSum (fun a _ => unitOf (¬ P.sharedAD σ τ a)) (fs.flatMap (P.collarAt i)) ≤
      ((fs.flatMap (P.collarAt i)).length : Int) := by
  have weight (E : List (Edge V)) :
      lineSum (P.fanWeight σ τ) E =
      3 * (lineSum (P.sameDet σ) E + lineSum (P.sameDet τ) E)
        - lineSum (fun a b => P.fanPot σ τ b - P.fanPot σ τ a) E := by
    induction E with
    | nil => simp [lineSum]
    | cons e E ih =>
      obtain ⟨a,b⟩ := e
      simp only [line_cons,ih,Setup.fanWeight]
      omega
  have parts (E : List (Edge V)) :
      lineSum (fun a _ => unitOf (P.sharedAD σ τ a)) E +
      lineSum (fun a _ => unitOf (¬ P.sharedAD σ τ a)) E = E.length := by
    induction E with
    | nil => simp [lineSum]
    | cons e E ih =>
      obtain ⟨a,b⟩ := e
      have k : unitOf (P.sharedAD σ τ a) + unitOf (¬ P.sharedAD σ τ a) = 1 := by
        by_cases h : P.sharedAD σ τ a <;> simp [unitOf,h]
      simp only [line_cons,List.length_cons]
      omega
  have total := P.incidence_bound surface i (P.fanRead σ τ) (P.fanWeight σ τ)
    (fun a _ => unitOf (P.sharedAD σ τ a))
    (fun _ _ _ uy yz zu _ my mz => P.fan_stay (all σ) go τ uy yz zu my mz)
    (fun _ _ _ ab my ya by' => P.fan_unit all go go' same same' diff ab my ya by')
  rw [weight,P.inner_on_collar (all σ) surface go,P.inner_on_collar (all τ) surface go',
    P.collar_gradient (all σ) surface i (P.fanPot σ τ)] at total
  have := P.inner_rigid (all σ) (all τ) surface go go' same same'
  have := parts (fs.flatMap (P.collarAt i))
  omega

theorem Setup.inner_pair_sixteen (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    16 * (P.innerSum fs σ i true).natAbs ≤ (fs.flatMap (P.collarAt i)).length := by
  by_cases nz : P.innerSum fs σ i true = 0
  · simp [nz]
  have := P.fan_total all surface go go' same same' diff
  have := P.combined_cost (all σ) (all τ) surface go go' same same' diff nz
  omega

theorem Setup.mixed_fan (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    12 * (P.innerSum fs σ i true).natAbs + 6 * (P.outerSum fs σ i).natAbs +
      6 * (P.outerSum fs τ i).natAbs ≤ (fs.flatMap (P.collarAt i)).length := by
  have := P.fan_total all surface go go' same same' diff
  have := P.outer_joint_cost (all σ) (all _) (all τ) surface go go' same same' diff
  omega

theorem Setup.pair_fourteen (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.net fs σ i ≠ 0) (nz' : P.net fs τ i ≠ 0) :
    14 ≤ (fs.flatMap (P.collarAt i)).length := by
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have go' : P.out τ i ≠ τ i := fun h => nz' (P.net_zero fs h)
  have := P.inner_pair_sixteen all surface go go' same same' diff
  by_cases lo : (fs.flatMap (P.collarAt i)).length < 14
  · have := P.short_joint all surface links same same' diff nz nz' lo
    omega
  · omega

end Xinghan.Joint
