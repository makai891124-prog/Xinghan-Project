import ThirteenVanish

/-! 十步输出是同一有限状态表的置换。单边保向可以推出双边保向。 -/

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

theorem Setup.stay_both (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (i : K G v x l c) (b : Bool)
    (one : ∀ ξ, ξ i = b → P.out ξ i = b) : ∀ ξ, P.out ξ i = ξ i := by
  let M := (Fixed.switchCube P.keys).filter fun ξ => decide (ξ i = b)
  have full := Fixed.cube_total P.key_mem
  have mem (ξ) : ξ ∈ M ↔ ξ i = b := by simp [M,full]
  have into : ∀ ξ ∈ M, P.out ξ ∈ M :=
    fun ξ h => (mem _).mpr (one _ ((mem _).mp h))
  intro ξ
  by_cases k : P.out ξ i = b
  · obtain ⟨η,w,h⟩ := Twin.closed_onto (g := P.out) ((Fixed.cube_nodup P.key_nd).filter _)
      (Nat.le_refl M.length) into
      (fun x _ y _ => P.out_inj (all x) (all y)) ((mem _).mpr k)
    have eq := P.out_inj (all η) (all ξ) h
    exact k.trans (eq ▸ ((mem _).mp w).symm)
  exact (Bool.eq_not_of_ne k).trans (Bool.eq_not_of_ne (mt (one ξ) k)).symm

theorem no_high_by_white {y z : Time → Ink} (oy : OpenTime y) (oz : OpenTime z)
    (ne : ∀ k, y k ≠ z k)
    (ys : y 0 = B ∧ stamp y 8)
    (zs : (z 0 = B ∧ stamp z 8) ∨ (z 0 = C ∧ stamp z 9))
    (white : winPulse (stamp y 2) (stamp y 3) (stamp y 4) (stamp y 5))
    (ya : y 5 = A) (high : dimAt (stamp z)) : False := by
  have y5 : ¬ stamp y 5 := by simp [stamp,ya]
  have y2 := mt white.2.2.mp y5
  have y1 : ¬ stamp y 1 := fun h => nomatch ((oy 0 (by decide)).2.mpr ys.1).symm.trans h
  have yc : ¬ stamp y 0 := by simp [stamp,ys.1]
  have z0 : ¬ stamp z 0 := (end_gap oz zs).2.2
  have z2 : ¬ stamp z 2 := fun k => high.elim (oz.gap 2 (by decide) k).1 (oz.gap 2 (by decide) k).2
  have f := open_cover oy oz ne 0 (by decide)
  change (stamp y 0 ∨ stamp y 1 ∨ stamp y 2) ∨ stamp z 0 ∨ stamp z 1 ∨ stamp z 2 at f
  have z1 : stamp z 1 := by grind only
  have z4 := high.resolve_left (oz.gap 1 (by decide) z1).2
  obtain ⟨z5,z6⟩ := oz.gap 4 (by decide) z4
  obtain ⟨y7,y6,_⟩ := end_gap oy (.inl ys)
  have z7 := (end_gap oz zs).1
  have d := open_cover oy oz ne 5 (by decide)
  change (stamp y 5 ∨ stamp y 6 ∨ stamp y 7) ∨ stamp z 5 ∨ stamp z 6 ∨ stamp z 7 at d
  grind only

theorem Setup.white_guard (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (my : P.owner y = some i) (mz : P.owner z = some i) (edge : (cut G v).edge y z)
    (hit : runHit G v x f (P.start σ) 4 y) (ay : P.half σ y = f A)
    (high : mask (P.half σ) z = (f B).1) : ∀ ξ, P.out ξ i = ξ i := by
  obtain ⟨ly,lz⟩ := P.finite.2 _ _ edge
  obtain ⟨b,h⟩ : ∃ β, P.start β y = f B := by
    rcases P.start_inside my σ with q|q
    · exact ⟨σ,q⟩
    exact ⟨toggleAt i σ,(P.start_inside my _).resolve_right (fun g =>
      ((P.flip_at_tag σ i y).mpr (P.owner_tag my).2) (q.trans g.symm))⟩
  apply P.stay_both all i (b i)
  intro ξ eq
  apply byContradiction
  intro ne
  have go : P.out ξ i ≠ ξ i := fun e => ne (e.trans eq)
  have hy := ((P.bit_eq (P.owner_tag my).2).mpr eq).trans h
  have by' := P.chart.separate ((P.history_ink (all ξ) 0 (by decide) y).trans hy)
  have sy := (P.seam_ends (all ξ) my go ly).resolve_right (fun k => nomatch by'.symm.trans k.1)
  have wy := not_not.mp (mt (P.quiet_four (all ξ) ly).mp
    (not_not.mpr ((P.half_hit (all σ) (all ξ) ly).mp hit)))
  have ya := (P.hit_static_five (all ξ) (all σ) ly
    ((P.half_hit (all σ) (all ξ) ly).mp hit)).trans
      (P.chart.separate ((P.five_color_at (all σ) ly).trans ay))
  exact no_high_by_white (P.open_time (all ξ) ly) (P.open_time (all ξ) lz)
    (P.time_ne (all ξ) edge) sy (P.seam_ends (all ξ) mz go lz) wy ya
    ((P.same_dim (all σ) (all ξ) lz).mp ((P.fifth_bc (all σ) lz).mp high))

/-! 单翻时，一个由共同入口直接供给的外部事件，会把入口连到 r 的 AD 分量。 -/

theorem Setup.toggle_diff (_P : Setup G v x l f c) (i : K G v x l c)
    (σ : Bits G v x l c) : σ i ≠ toggleAt i σ i := by
  simp [toggleAt,ReturnOrder.set_at]

theorem Setup.relay_aligned (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (gate : P.gateAt fs i z u) (feed : P.feeds σ i z y)
    (other : runHit G v x f (P.start τ) 0 z) : P.alignedAt τ z ∧ P.syncH τ z = 1 := by
  have h := P.feed_signal hs ht surface links go go' diff gate feed other
  have y4 := P.feed_four hs ht surface links go go' diff gate feed other
  obtain ⟨_,yb,y8⟩ := P.change_feed hs ht go go' diff feed
  obtain ⟨my,_,zy,b,by',d,bd,ev⟩ := feed
  have zu := P.actual_gate surface gate
  obtain ⟨mz,ly⟩ := P.finite.2 _ _ zy
  have mb := (P.finite.2 _ _ by').1
  have b0 : ¬ stamp (P.history τ b) 0 := by
    rw [P.initial_d ht,← P.frozen_ad same same' bd.1,← P.initial_d hs]
    exact (P.collar_pair hs (P.collar_symm bd)).1 0 ev.1
  have bH := (P.same_dim hs ht mb).mp (.inl ev.2.2.2)
  have yH := (P.same_dim hs ht ly).mp (.inr y4)
  have ba := (P.ad_two bd.1 τ).resolve_right (mt (P.initial_d ht).mpr b0)
  have n : ¬ runHit G v x f (P.start τ) 0 b :=
    fun e => P.cross_mask_clash ht by' bd.1 ba ((P.history_ink ht 0 (by decide) y).symm.trans
      (congrArg f yb)) e bH yH
  have b1 : stamp (P.history τ b) 1 :=
    byContradiction fun m => n ((P.opening ht bd).1.mpr ⟨b0,m⟩)
  have b3 := (P.open_time ht mb).gap 1 (by decide) b1
  have b4 := ((P.same_dim hs ht mb).mp (.inl ev.2.2.2)).resolve_left b3.2
  have y3 := ((P.same_dim hs ht ly).mp (.inr y4)).resolve_right
    (fun w => P.hist_ne ht by' 4 (Eq.trans b4 (Eq.symm w)))
  have oy := P.open_time ht ly
  have oz := P.open_time ht mz
  have y5 := (oy.gap 3 (by decide) y3).2
  have y6 : ¬ stamp (P.history τ y) 6 := fun w => (oy.gap 6 (by decide) w).2 y8
  obtain ⟨z0,z1⟩ := (P.opening ht zu).1.mp other
  have t : P.syncH τ z = 1 := (P.equal_H ht hs mz).trans h.1
  obtain ⟨z3,z4,q⟩ := (P.hinge_iff ht mz).mp t
  have z2 : stamp (P.history τ z) 2 := by
    have c := open_cover oz oy (P.time_ne ht zy) 0 (by decide)
    have w0 : ¬ stamp (P.history τ y) 0 := by simp [stamp,yb]
    have w1 : ¬ stamp (P.history τ y) 1 :=
      fun k => nomatch ((oy 0 (by decide)).2.mpr yb).symm.trans k
    have w2 : ¬ stamp (P.history τ y) 2 := fun k => (oy.gap 2 (by decide) k).1 y3
    change (stamp (P.history τ z) 0 ∨ stamp (P.history τ z) 1 ∨ stamp (P.history τ z) 2) ∨
      stamp (P.history τ y) 0 ∨ stamp (P.history τ y) 1 ∨ stamp (P.history τ y) 2 at c
    grind only
  have z5 : ¬ stamp (P.history τ z) 5 := fun k => q (iff_of_true z2 k)
  have c := open_cover oz oy (P.time_ne ht zy) 4 (by decide)
  have w4 := (oy.gap 3 (by decide) y3).1
  change (stamp (P.history τ z) 4 ∨ stamp (P.history τ z) 5 ∨ stamp (P.history τ z) 6) ∨
    stamp (P.history τ y) 4 ∨ stamp (P.history τ y) 5 ∨ stamp (P.history τ y) 6 at c
  have z6 : stamp (P.history τ z) 6 := by grind only
  exact ⟨iff_of_false z0 (oz.gap 6 (by decide) z6).1,t⟩

theorem Setup.relay_on (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (gate : P.gateAt fs i z u) (feed : P.feeds σ i z y)
    (other : runHit G v x f (P.start τ) 0 z) : Reach (cut G v).edge c z (x r) := by
  obtain ⟨sync,H⟩ := P.relay_aligned (all σ) (all τ) surface links go go' same same' diff gate feed other
  exact P.anchor_H all (P.actual_gate surface gate) sync (by omega)

theorem Setup.feed_anchor (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out (toggleAt i σ) i ≠ toggleAt i σ i)
    (gate : P.gateAt fs i z u) (feed : P.feeds σ i z y)
    (dual : P.dualHit σ i z) : Reach (cut G v).edge c z (x r) := by
  have mi := P.bc_iff.mpr ⟨_,feed.1⟩
  exact P.relay_on all surface links go go' (ρ := σ) (fun _ _ => rfl)
    (fun _ o => ReturnOrder.set_off _ _ (fun h => o (h.symm ▸ mi)))
    (P.toggle_diff i σ) gate feed dual.2

/-! 用一条三角形闭链的积分比较两条根路径。允许外部路径重叠。 -/

def Setup.rootGate (P : Setup G v x l f c)
    (fs : List (Ten.Face V)) (i : K G v x l c) :=
  ∃ a b, P.gateAt fs i a b ∧ Reach (cut G v).edge c a (x r)

def Setup.outsidePath (P : Setup G v x l f c) (i : K G v x l c) (a b : V) :=
  Walk (cut G v).edge (fun u => P.owner u ≠ some i) a b

theorem Setup.same_bank (P : Setup G v x l f c)
    {φ : V → Int} (eq : ∀ b d, (cut G v).edge b d → P.throat i j b d = φ d - φ b)
    {Q : V → Prop} (flat : ∀ a b, Q a → Q b → P.throat i j a b = 0)
    (path : Walk (cut G v).edge Q a b) : φ a = φ b := by
  induction path with
  | start => rfl
  | @step u z h e k ih =>
    have t := (eq _ _ (Reduction.undirect e)).symm.trans (flat _ _ h.ends k)
    omega

theorem trace_inside {Q : V → Prop} (way : Reach (cut G v).edge c a b)
    (h : ∀ u, Reach (cut G v).edge c a u → Q u) : Walk (cut G v).edge Q a b := by
  induction way with
  | start => exact .start (h _ (here _ _ _))
  | step w e m ih =>
    exact ih.step (e.imp And.left And.left) (h _ (w.step e m))

theorem Setup.outside_fixed (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge)
    (anchor : P.rootGate fs i) (gate : P.gateAt fs i b d)
    (path : P.outsidePath i (x s) b) : tag (cut G v).edge (lanePin x l) c b = none := by
  obtain ⟨a,l',g,way⟩ := anchor
  obtain ⟨ad,_,_,y,my,ya,_⟩ := P.actual_gate surface g
  obtain ⟨bd,_,_,z,mz,zb,_⟩ := P.actual_gate surface gate
  apply byContradiction
  intro notpinned
  obtain ⟨j,tj⟩ := Option.ne_none_iff_exists'.mp notpinned
  obtain ⟨φ,eq⟩ := P.throat_exact fill bd tj i
  have outside {a b} (p : P.outsidePath i a b) : φ a = φ b :=
    P.same_bank eq (Q := fun u => P.owner u ≠ some i)
      (fun _ _ au bu => by simp [Setup.throat,unitOf,au,bu]) p
  have go : P.outsidePath i a (x s) := by
    have reach : P.outsidePath i a (x r) :=
      trace_inside way (fun _ h k => ad ((mask_along h).trans (P.owner_tag k).1))
    exact Walk.step reach (.inl (P.wheel.edge r)) (P.rim_outside i _)
  have same := (outside go).trans (outside path)
  have inside : Walk (cut G v).edge (fun u => P.owner u = some i) y z := by
    have w := P.tag_walk (P.owner_tag my).2 (P.owner_tag mz).2
    apply trace_inside w
    intro k h
    have mc := (mask_along h).symm.trans (P.owner_tag my).1
    have tag' := (tag_eq (lanePin x l) h).symm.trans (P.owner_tag my).2
    simp [Setup.owner,mc,tag']
  have avoid {u} (m : P.owner u = some i) :
      tag (cut G v).edge (lanePin x l) c u ≠ some j :=
    fun e => bd ((P.tag_mask tj e).trans (P.owner_tag m).1)
  have both := P.same_bank eq (Q := fun u => P.owner u = some i)
    (fun _ _ t h => by simp [Setup.throat,unitOf,avoid t,avoid h]) inside
  have e := eq _ _ ya
  have k := eq _ _ zb
  have no : tag (cut G v).edge (lanePin x l) c a = none :=
    (tag_eq _ way).trans (tag_pin _ _ (.inr ⟨r,rfl⟩))
  simp [Setup.throat,unitOf,no,tj,mz,avoid my,avoid mz] at e k
  omega

theorem Setup.outside_on (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge)
    (anchor : P.rootGate fs i) (gate : P.gateAt fs i b d)
    (path : P.outsidePath i (x s) b) : P.alignedAt σ b := by
  obtain ⟨a,l',g,way⟩ := anchor
  obtain ⟨ad,_,_,y,my,ya,_⟩ := P.actual_gate surface g
  obtain ⟨bd,_,_,z,mz,zb,_⟩ := P.actual_gate surface gate
  apply byContradiction
  intro off
  obtain ⟨j,tj⟩ := P.side_exclusion hs my mz ya zb ad bd way off
  rw [P.outside_fixed surface fill ⟨a,l',g,way⟩ gate path] at tj
  contradiction

/-! 从 s 到事件的路径首次接触分量时，外部前缀在单翻两侧都保留。 -/

def Setup.bothS (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (z : V) :=
  Walk (cut G v).edge (fun u => ¬ i.val u ∧ Two (P.start σ) (f A) (f C) u ∧
    Two (P.start (toggleAt i σ)) (f A) (f C) u) (x Seat.s) z

theorem Setup.s_gate (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (bd : P.collar i b d) (found : Link (cut G v).edge (P.start σ) (f A) (f C) (x s) b) :
    ∃ z t, P.gateAt fs i z t ∧ P.bothS σ i z := by
  obtain ⟨y,own,yb,_⟩ := bd.2.2.2
  have mi := P.bc_iff.mpr ⟨y,own⟩
  have rim (j) : P.owner (x j) ≠ some i := by
    have pin : lanePin x l (x j) := .inr ⟨j,rfl⟩
    simp [Setup.owner,tag_pin _ _ pin]
  have both {u} (off : P.owner u ≠ some i) (ac : Two (P.start σ) (f A) (f C) u) :
      ¬ i.val u ∧ Two (P.start σ) (f A) (f C) u ∧
        Two (P.start (toggleAt i σ)) (f A) (f C) u := by
    have no : ¬ i.val u := fun m => off (by simp [Setup.owner,P.bc_member mi m,tag_of_mem i m])
    have same : P.start σ u = P.start (toggleAt i σ) u :=
      byContradiction fun h => no ((P.single_source (i := i)
        (fun k n => (ReturnOrder.set_off _ _ n).symm)
        (by simp [ReturnOrder.set_at]) u).mp h)
    exact ⟨no,ac,by unfold Two; rw [← same]; exact ac⟩
  apply byContradiction
  intro none
  have safe {z} (hit : Link (cut G v).edge (P.start σ) (f A) (f C) (x s) z) :
      P.bothS σ i z ∧ P.owner z ≠ some i ∧
      ∀ y, (cut G v).edge z y → P.owner y ≠ some i := by
    have next {t r} (ok : P.bothS σ i t) (out : P.owner t ≠ some i)
        (tr : (cut G v).edge t r) (off : P.owner r ≠ some i) :
        P.bothS σ i t ∧ P.owner t ≠ some i ∧
        ∀ y, (cut G v).edge t y → P.owner y ≠ some i := by
      refine ⟨ok,out,fun y ty my => ?_⟩
      obtain ⟨u,w,yes,no,face⟩ := links t (fun k => P.owner k = some i) ⟨y,ty,my⟩ ⟨r,tr,off⟩
      have gate : P.gateAt fs i t w :=
        face.imp (fun h => P.link_edge surface h yes out no) (fun h => P.link_edge surface h yes no out)
      exact none ⟨t,w,gate,ok⟩
    induction hit with
    | start ok => exact next (.start (both (rim _) ok)) (rim _) (P.wheel.edge Seat.s) (rim _)
    | step _ adj ok ih =>
      have edge := adj.elim id (cut G v).symm
      have out := ih.2.2 _ edge
      exact next (ih.1.step adj (both out ok)) out ((cut G v).symm edge) ih.2.1
  exact (safe found).2.2 _ ((cut G v).symm yb) own

theorem Setup.s_idle (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (fill : TriangleSpan (cut G v).edge)
    (anchor : P.rootGate fs i) (nz : P.outerSum fs σ i ≠ 0) :
    ∃ z u, P.gateAt fs i z u ∧ P.idle σ (toggleAt i σ) i z := by
  obtain ⟨b,d,_,bd,k⟩ := P.outer_event surface nz
  obtain ⟨_,back⟩ := P.event_roots (all σ) (all _) bd k
  obtain ⟨z,u,g,path⟩ := P.s_gate surface links bd back
  have later : Link (cut G v).edge (P.start (toggleAt i σ)) (f A) (f C) (x s) z :=
    Fixed.stay_inside path (fun _ h => h.ends.2.1)
  have earlier : Link (cut G v).edge (P.start σ) (f A) (f C) (x s) z := by
    have q : Link (cut G v).edge (P.start (toggleAt i (toggleAt i σ))) (f A) (f C) (x s) z :=
      Fixed.stay_inside path (fun _ h => h.ends.2.2)
    rwa [toggle_inverse] at q
  have out : P.outsidePath i (x s) z := Fixed.stay_inside path (fun _ h m =>
    h.ends.1 ((tag_mem_iff i _).mp (P.owner_tag m).2))
  refine ⟨z,u,g,?_,?_,.inl (P.outside_on (all σ) surface fill anchor g out)⟩
  · intro h
    have d := (P.initial_d (all σ)).mp h
    rcases earlier.ends with e|e <;> exact nomatch P.chart.separate (d.symm.trans e)
  · rintro (h|h)
    · exact P.ac_disjoint (all σ) h.1 earlier
    · exact P.ac_disjoint (all _) h.1 later

/-! 若两份单翻起点各自需要一处不共用的备用入口，就连同共同入口计三次。 -/

theorem Setup.three_flags (P : Setup G v x l f c)
    (hs : P.live σ) (surface : Surface (cut G v).edge x fs)
    (R : V → Prop)
    (ga : P.gateAt fs i a d) (gb : P.gateAt fs i b e) (gz : P.gateAt fs i z u)
    (ra : R a) (rb : R b) (rz : R z)
    (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z) :
    3 ≤ lineSum (fun k _ => unitOf (R k)) (fs.flatMap (P.collarAt i)) := by
  let S := fun v => R v ∧ v ≠ z
  let T := fun v => R v ∧ v = z
  have h := P.flagCount_one S hs surface ga ⟨ra,az⟩
  have k := (P.flagCount_one T hs surface gz ⟨rz,rfl⟩).1
  have ne : lineSum (fun k _ => unitOf (S k)) (fs.flatMap (P.collarAt i)) ≠ 1 := fun t => ab (h.2 t _ _ gb ⟨rb,bz⟩).symm
  have add (L : List (Edge V)) : lineSum (fun k _ => unitOf (R k)) L =
      lineSum (fun k _ => unitOf (S k)) L + lineSum (fun k _ => unitOf (T k)) L := by
    induction L with
    | nil => simp [lineSum]
    | cons v L ih =>
      obtain ⟨r,t⟩ := v
      have eq : unitOf (R r) = unitOf (S r) + unitOf (T r) := by
        by_cases ha : r = z <;> simp [S,T,unitOf,ha]
      simp only [line_cons,eq,ih]
      omega
  rw [add]
  omega

theorem Setup.pair_anchor (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out (toggleAt i σ) i ≠ toggleAt i σ i)
    (nz : P.outerSum fs σ i ≠ 0) (nz' : P.outerSum fs (toggleAt i σ) i ≠ 0)
    (small : P.reserves fs σ (toggleAt i σ) i < 3) : P.rootGate fs i := by
  let τ := toggleAt i σ
  have back : toggleAt i τ = σ := toggle_inverse i σ
  have h {ξ : Bits G v x l c} (q : P.out ξ i ≠ ξ i)
      (q' : P.out (toggleAt i ξ) i ≠ toggleAt i ξ i)
      (m : P.outerSum fs ξ i ≠ 0)
      (safe : ∀ a w, P.gateAt fs i a w → P.spare ξ i a → P.dualHit ξ i a) :
      P.rootGate fs i := by
    obtain ⟨a,b,y,g,r,d⟩ := P.first_relay (all ξ) (all _) surface links m safe
    exact ⟨a,b,g,P.feed_anchor all surface links q q' g d (safe a b g r)⟩
  by_cases l : ∀ a w, P.gateAt fs i a w → P.spare σ i a → P.dualHit σ i a
  · exact h go go' nz l
  by_cases r : ∀ a w, P.gateAt fs i a w → P.spare τ i a → P.dualHit τ i a
  · exact h go' (by rw [toggle_inverse]; exact go) nz' r
  obtain ⟨a,p⟩ := not_forall.mp l
  obtain ⟨d,p⟩ := not_forall.mp p
  obtain ⟨ga,p⟩ := not_imp.mp p
  obtain ⟨ra,na⟩ := not_imp.mp p
  obtain ⟨b,q⟩ := not_forall.mp r
  obtain ⟨e,q⟩ := not_forall.mp q
  obtain ⟨gb,q⟩ := not_imp.mp q
  obtain ⟨rb,nb⟩ := not_imp.mp q
  obtain ⟨_,_,z,u,_,_,_,gz,_,path,_⟩ := P.outer_bypass (all σ) (all _) surface links go nz
  have both := P.prefix_hits path
  have rz : P.reserve σ τ i z := .inl (P.dual_spare (all σ) (all _) both)
  have ab : a ≠ b := by rintro rfl; exact na ⟨ra.1,rb.1⟩
  have az : a ≠ z := by rintro rfl; exact na both
  have bz : b ≠ z := by
    rintro rfl
    exact nb ⟨rb.1,by rw [back]; exact both.1⟩
  exact (Int.not_le.mpr small (P.three_flags (all σ) surface (P.reserve σ τ i)
    ga gb gz (.inl ra) (.inr rb) rz ab az bz)).elim

/-! 对角见证与只翻一位的相邻见证有不同的长度下界。 -/

theorem Setup.adjacent_cost (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out (toggleAt i σ) i ≠ toggleAt i σ i)
    (fill : TriangleSpan (cut G v).edge)
    (mi : i ∈ P.bc)
    (nz : P.outerSum fs σ i ≠ 0) (nz' : P.outerSum fs (toggleAt i σ) i ≠ 0) :
    6 * (P.outerSum fs σ i).natAbs + 6 * (P.outerSum fs (toggleAt i σ) i).natAbs + 6 ≤
      (fs.flatMap (P.collarAt i)).length := by
  have same : Frozen P.bc σ σ := fun _ _ => rfl
  have same' : Frozen P.bc σ (toggleAt i σ) :=
    fun k o => ReturnOrder.set_off _ _ (fun h => o (h.symm ▸ mi))
  have diff := P.toggle_diff i σ
  by_cases sm : P.reserves fs σ (toggleAt i σ) i < 3
  · have anchor := P.pair_anchor all surface links go go' nz nz' sm
    obtain ⟨u,v,g,h⟩ := P.s_idle all surface links fill anchor nz
    have p := (P.flagCount_one _ (all σ) surface g h).1
    have k := P.spare_twice all surface links go go' diff nz nz'
    have t := P.outer_account (all σ) (all _) (all _) surface go go' same same' diff
    omega
  have := P.outer_reserve (all σ) (all _) (all _) surface go go' same same' diff
  omega

theorem Setup.adjacent_eighteen (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (fill : TriangleSpan (cut G v).edge)
    (mi : i ∈ P.bc)
    (nz : P.net fs σ i ≠ 0) (nz' : P.net fs (toggleAt i σ) i ≠ 0) :
    18 ≤ (fs.flatMap (P.collarAt i)).length := by
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have go' : P.out (toggleAt i σ) i ≠ toggleAt i σ i := fun h => nz' (P.net_zero fs h)
  have same : Frozen P.bc σ σ := fun _ _ => rfl
  have same' : Frozen P.bc σ (toggleAt i σ) :=
    fun k o => ReturnOrder.set_off _ _ (fun h => o (h.symm ▸ mi))
  have diff := P.toggle_diff i σ
  by_cases zero : P.innerSum fs σ i true = 0
  · have := P.inner_rigid (all σ) (all _) surface go go' same same'
    have := P.integer_balance (all σ) surface go true
    have := P.integer_balance (all _) surface go' true
    have := P.adjacent_cost all surface links go go' fill mi (by omega) (by omega)
    omega
  have := P.inner_pair_eighteen all surface links fill go go' same same' diff zero
  omega

end Xinghan.Joint
