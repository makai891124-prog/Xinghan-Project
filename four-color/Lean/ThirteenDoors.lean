import ThirteenOutside

/-! 第二份见证与单翻起点不必相同。分别用它们控制初色、第二步和第七步。 -/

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
open Xinghan.Ten (stamp)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}

theorem Setup.dual_aligned (P : Setup G v x l f c)
    (hs : P.live σ) (hd : P.live (toggleAt i σ)) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (gate : P.gateAt fs i z u) (feed : P.feeds σ i z y)
    (dual : P.dualHit σ i z) : P.alignedAt τ z ∧ P.syncH τ z = 1 := by
  by_cases hit : runHit G v x f (P.start τ) 0 z
  · exact P.relay_aligned hs ht surface links go go' same same' diff gate feed hit
  let δ := toggleAt i σ
  obtain ⟨⟨yc,y9⟩,_⟩ := P.change_feed hs ht go go' diff feed
  obtain ⟨y1,y5⟩ := P.feed_start hs surface links go feed yc y9
  have zy := feed.2.2.1
  have zu := P.actual_gate surface gate
  obtain ⟨mz,my⟩ := P.finite.2 _ _ zy
  have yb := (P.start_inside feed.1 δ).resolve_right
    (fun k => ((P.flip_at_tag σ i y).mpr (P.owner_tag feed.1).2) (feed.2.1.trans k.symm))
  have y0 := P.chart.separate ((P.history_ink hd 0 (by decide) y).trans yb)
  have y2 : ¬ stamp (P.history δ y) 2 := by
    intro t
    have gap := (P.open_time hd my).gap 2 (by decide) t
    have n := mt (P.same_dim hs hd my).mp (not_or.mpr gap)
    have n₂ := ((P.open_time hs my).gap 1 (by decide) y1).1
    have h : runHit G v x f (P.start σ) 4 y :=
      not_not.mp (mt (P.quiet_four hs my).mpr (not_not.mpr
        ⟨(not_or.mp n).1,(not_or.mp n).2,iff_of_false n₂ y5⟩))
    have h' := (P.half_hit hs hd my).mp h
    have nd : ¬ stamp (P.history δ y) 5 := fun e =>
      y5 ((P.hit_static_five hs hd my h).trans e)
    exact (P.quiet_four hd my).mp (fun w => nd (w.2.2.mp t)) h'
  have z2 : stamp (P.history δ z) 2 := by
    apply byContradiction
    intro no
    obtain ⟨z0,z1⟩ := (P.opening hd zu).1.mp dual.2
    have za : P.history δ z 2 = A :=
      not_not.mp (mt ((P.collar_clock hd zu).notA 0).mpr (not_or.mpr ⟨z0,not_or.mpr ⟨z1,no⟩⟩))
    exact y2 (b_second (P.open_time hd my) y0 (fun e => P.hist_ne hd zy 2 (za.trans e.symm)))
  have t0 : ¬ stamp (P.history τ z) 0 := by
    rw [P.initial_d ht,← P.frozen_ad same same' zu.1,← P.initial_d hs]
    exact ((P.opening hs zu).1.mp dual.1).1
  have t1 : stamp (P.history τ z) 1 :=
    byContradiction fun n => hit ((P.opening ht zu).1.mpr ⟨t0,n⟩)
  have t2 := ((P.open_time ht mz).gap 1 (by decide) t1).1
  have gap := (P.open_time hd mz).gap 2 (by decide) z2
  have d5 : ¬ stamp (P.history δ z) 5 := by
    intro k
    have h := not_not.mp (mt (P.quiet_four hd mz).mpr (not_not.mpr
      ⟨gap.1,gap.2,iff_of_true z2 k⟩))
    have t : stamp (P.history τ z) 5 := (P.hit_static_five ht hd mz
      ((P.half_hit hd ht mz).mp h)).trans k
    exact (P.quiet_four ht mz).mp (fun w => t2 (w.2.2.mpr t)) ((P.half_hit hd ht mz).mp h)
  have on' : P.syncH τ z = 1 := (P.equal_H ht hd mz).trans
    ((P.hinge_iff hd mz).mpr ⟨gap.1,gap.2,fun e => d5 (e.mp z2)⟩)
  have t5 : stamp (P.history τ z) 5 := byContradiction fun h =>
    ((P.hinge_iff ht mz).mp on').2.2 (iff_of_false t2 h)
  have sync := iff_of_false t0 ((P.open_time ht mz).gap 5 (by decide) t5).2
  exact ⟨sync,on'⟩

theorem Setup.dual_anchor (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (gate : P.gateAt fs i z u) (feed : P.feeds σ i z y)
    (dual : P.dualHit σ i z) : P.rootGate fs i := by
  obtain ⟨sync,H⟩ := P.dual_aligned (all σ) (all _) (all τ) surface links go go'
    same same' diff gate feed dual
  exact ⟨z,u,gate,P.anchor_H all (P.actual_gate surface gate) sync (by omega)⟩

/-! 从事件走回边界，记录单翻后分别连接 s 和 p 的两处入口，中间共用一个内点。 -/

def Setup.overlap (P : Setup G v x l f c) (fs : List (Ten.Face V)) (σ : Bits G v x l c)
    (i : K G v x l c) (a z : V) :=
  (∃ d w, P.gateAt fs i a d ∧ P.gateAt fs i z w) ∧
  runHit G v x f (P.start σ) 0 a ∧
  Link (cut G v).edge (P.start (toggleAt i σ)) (f A) (f C) (x s) a ∧
  P.dualHit σ i z ∧
  ∃ y, P.owner y = some i ∧ P.start σ y = f C ∧
    (cut G v).edge a y ∧ (cut G v).edge z y

theorem Setup.true_overlap (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (nz : P.outerSum fs σ i ≠ 0) :
    ∃ a z, P.overlap fs σ i a z := by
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
        (P.owner u = some i ∧ ∃ a d, P.gateAt fs i a d ∧ (cut G v).edge a u ∧
          runHit G v x f (P.start σ) 0 a ∧ lost a)) := by
    induction walk with
    | start => exact ⟨old,.inl ⟨ob,new⟩⟩
    | @step u z prev adj ok ih =>
      have e := adj.elim id (cut G v).symm
      have reach := ih.1.step adj ok.1
      refine ⟨reach,?_⟩
      rcases ih.2 with ⟨out,right⟩|⟨inside,fromA⟩
      · by_cases mz : P.owner z = some i
        · obtain ⟨w,gate⟩ := P.contact_gate surface links out (prev.ends.2 out) mz e
          exact .inr ⟨mz,u,w,gate,e,ih.1,right⟩
        · exact .inl ⟨mz,right.step adj (by unfold Two; rw [← P.outer_common_color mi σ mz]; exact ok.1)⟩
      · have cu := on inside prev.ends.1
        have out : P.owner z ≠ some i :=
          fun mz => (valid (pin := lanePin x l) P.proper σ).1 u z e (cu.trans (on mz ok.1).symm)
        obtain ⟨w,gate⟩ := P.contact_gate surface links out (ok.2 out) inside ((cut G v).symm e)
        have miss : ¬ runHit G v x f (P.start (toggleAt i σ)) 0 z := by
          intro hit
          obtain ⟨a,h,g,au,left,right⟩ := fromA
          exact none ⟨a,z,⟨h,w,g,gate⟩,left,right,⟨reach,hit⟩,u,inside,cu,au,(cut G v).symm e⟩
        exact .inl ⟨out,P.dual_root ht (P.finite.2 _ _ e).2
          (by unfold Two; rw [← P.outer_common_color mi σ out]; exact ok.1) miss⟩
  obtain ⟨reach,finish⟩ := keep pruned
  rcases finish with ⟨_,right⟩|⟨inside,_⟩
  · exact P.no_common_rim hs ht reach right j rfl
  · exact P.rim_outside i j inside

/-! 同两个位置不能同时由两种相反初色的内点连接。 -/

theorem Setup.overlap_distinct (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (h : P.overlap fs σ i a b) : a ≠ b := by
  intro e
  subst b
  exact P.ac_disjoint (all _) h.2.2.2.1.2 h.2.2.1

theorem Setup.no_rejoin (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (diff : σ i ≠ τ i)
    (h : P.overlap fs σ i a b)
    (m : P.owner y = some i) (cy : P.start τ y = f C)
    (ay : (cut G v).edge a y) (by' : (cut G v).edge b y) : False := by
  have eq : toggleAt i σ i = τ i := by
    exact (Bool.eq_not_of_ne (Ne.symm (P.toggle_diff i σ))).trans
      (Bool.eq_not_of_ne (Ne.symm diff)).symm
  have c' := ((P.bit_eq (P.owner_tag m).2).mpr eq).trans cy
  have s := h.2.2.1
  have p := h.2.2.2.1.2
  exact P.ac_disjoint (all _) ((p.step (.inl by') (.inr c')).step (.inr ay) s.ends) s

theorem Setup.overlap_flags (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (no : ¬ P.rootGate fs i) (h : P.overlap fs σ i a b) :
    ∃ d e, P.gateAt fs i a d ∧ P.gateAt fs i b e ∧ P.spare σ i a ∧ P.spare σ i b := by
  obtain ⟨⟨d,e,g,k⟩,on',_,dual,y,my,cy,ay,by'⟩ := h
  exact ⟨d,e,g,k,⟨on',fun act => no (P.dual_anchor all surface links go go' same same' diff k
    ⟨my,cy,by',a,ay,act⟩ dual)⟩,P.dual_spare (all _) (all _) dual⟩

theorem Setup.outer_anchor (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.outerSum fs σ i ≠ 0) (nz' : P.outerSum fs τ i ≠ 0)
    (small : P.reserves fs σ τ i < 3) : P.rootGate fs i := by
  apply byContradiction
  intro no
  obtain ⟨a,b,h⟩ := P.true_overlap (all σ) (all _) surface links nz
  obtain ⟨z,w,k⟩ := P.true_overlap (all τ) (all _) surface links nz'
  obtain ⟨d,e,ga,gb,ra,rb⟩ := P.overlap_flags all surface links go go' same same' diff no h
  obtain ⟨g,u,gz,gw,rz,rw⟩ :=
    P.overlap_flags all surface links go' go same' same (Ne.symm diff) no k
  have ab := P.overlap_distinct all h
  have zw := P.overlap_distinct all k
  have cover {z g} (gate : P.gateAt fs i z g) (flag : P.spare τ i z) : z = a ∨ z = b := by
    apply or_iff_not_imp_left.mpr
    intro za
    exact byContradiction fun zb => (Int.not_le.mpr small)
      (P.three_flags (all σ) surface (P.reserve σ τ i) ga gb gate (.inl ra) (.inl rb)
        (.inr flag) ab (Ne.symm za) (Ne.symm zb))
  obtain ⟨y,m,c',zy,wy⟩ := k.2.2.2.2
  rcases cover gz rz with rfl|rfl <;> rcases cover gw rw with rfl|rfl
  · exact zw rfl
  · exact P.no_rejoin all diff h m c' zy wy
  · exact P.no_rejoin all diff h m c' wy zy
  · exact zw rfl

/-! 删去自由分量 i 后，从轮边界还能走到的点。外部的定义与换色选择无关。 -/

def Setup.ext (P : Setup G v x l f c) (i : K G v x l c) (a : V) :=
  P.outsidePath i (x s) a

theorem Setup.s_ext (P : Setup G v x l f c) (i : K G v x l c) : P.ext i (x s) :=
  Walk.start (P.rim_outside i _)

theorem Setup.extend_out (P : Setup G v x l f c)
    (ea : P.ext i a) (ab : (cut G v).edge a b) (off : P.owner b ≠ some i) :
    P.ext i b := Walk.step ea (.inl ab) off

theorem Setup.p_ext (P : Setup G v x l f c) (i : K G v x l c) : P.ext i (x p) :=
  P.extend_out (P.extend_out (P.s_ext i) (P.wheel.edge s) (P.rim_outside i _))
    (P.wheel.edge t) (P.rim_outside i _)

theorem Setup.ext_out (P : Setup G v x l f c) (h : P.ext i a) :
    P.owner a ≠ some i := by
  unfold Setup.ext Setup.outsidePath at h
  exact h.ends

theorem Setup.ext_next (P : Setup G v x l f c) (h : P.ext i a) : P.outNeighbor i a := by
  cases h with
  | start => exact ⟨_,P.wheel.edge s,P.rim_outside i _⟩
  | step k e _ => exact ⟨_,(cut G v).symm (Reduction.undirect e),k.ends⟩

theorem Setup.ext_tag (P : Setup G v x l f c) (ee : P.ext i a)
    (ta : tag (cut G v).edge (lanePin x l) c a = some j)
    (tb : tag (cut G v).edge (lanePin x l) c b = some j) : P.ext i b := by
  have move := P.tag_walk ta tb
  have rest : P.outsidePath i a b := by
    apply trace_inside move
    intro k t h
    have eq := (mask_along t).trans (P.owner_tag h).1
    have hk := (tag_eq (lanePin x l) t).trans (P.owner_tag h).2
    exact P.ext_out ee (by simp [Setup.owner,eq,hk])
  exact Walk.append ee rest

theorem Setup.ext_anchor (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge)
    (anchor : P.rootGate fs i) (gate : P.gateAt fs i a b) (path : P.ext i a)
    (j : K G v x l c) : P.ext j a := by
  have g := P.actual_gate surface gate
  have sync := P.outside_on hs surface fill anchor gate path
  have fixed := P.outside_fixed surface fill anchor gate path
  have reach := (P.rim_link hs g.1 (P.finite.2 _ _ g.2.2.1).1 sync).resolve_left (by simp [fixed])
  have trail : P.outsidePath j a (x r) :=
    trace_inside reach (fun _ h m => g.1 ((mask_along h).trans (P.owner_tag m).1))
  exact Reduction.reverse_walk (Walk.step trail (.inl (P.wheel.edge r)) (P.rim_outside j _))

noncomputable def Setup.mix (P : Setup G v x l f c) (i : K G v x l c)
    (σ τ : Bits G v x l c) (j : K G v x l c) :=
  if ∃ a, P.ext i a ∧ tag (cut G v).edge (lanePin x l) c a = some j then σ j else τ j

theorem Setup.mix_spec (P : Setup G v x l f c) (i : K G v x l c) (σ τ : Bits G v x l c) :
    (∀ a, P.ext i a → P.start (P.mix i σ τ) a = P.start σ a) ∧
      (∀ a, ¬ P.ext i a → P.start (P.mix i σ τ) a = P.start τ a) := by
  let E (j : K G v x l c) := ∃ a, P.ext i a ∧ tag (cut G v).edge (lanePin x l) c a = some j
  constructor
  · intro a h
    cases e : tag (cut G v).edge (lanePin x l) c a with
    | none => simp [Setup.start,realize,e,BitFiber.read]
    | some j => exact (P.bit_eq e).mpr (ite_eq_left (show E j from ⟨a,h,e⟩))
  intro a n
  cases e : tag (cut G v).edge (lanePin x l) c a with
  | none => simp [Setup.start,realize,e,BitFiber.read]
  | some j =>
    have m : ¬ E j := by
      rintro ⟨b,k,t⟩
      exact n (P.ext_tag k t e)
    exact (P.bit_eq e).mpr (ite_eq_right m)

theorem Setup.paste_ext (P : Setup G v x l f c) (i : K G v x l c) (σ τ : Bits G v x l c) :
    ∃ ξ, (∀ a, P.ext i a → P.start ξ a = P.start σ a) ∧
      (∀ a, ¬ P.ext i a → P.start ξ a = P.start τ a) :=
  ⟨P.mix i σ τ,P.mix_spec i σ τ⟩

/-! 从外侧靠近分量的 A 色入口。在临界长度上恰有两个，分别通向两根。 -/

def Setup.door (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) (a : V) : Prop :=
  P.ext i a ∧ P.start σ a = f A ∧ ∃ b, P.gateAt fs i a b

def Setup.along (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (j : Seat) (a : V) :=
  Walk (cut G v).edge (fun u => P.ext i u ∧ Two (P.start σ) (f A) (f C) u) (x j) a

theorem Setup.along_link (P : Setup G v x l f c) {k : Seat}
    (path : P.along σ i k a) (same : ∀ u, P.ext i u → P.start τ u = P.start σ u) :
    Link (cut G v).edge (P.start τ) (f A) (f C) (x k) a :=
  Fixed.stay_inside path (fun _ h => by unfold Two; rw [same _ h.ends.1]; exact h.ends.2)

theorem Setup.along_out (P : Setup G v x l f c) {k : Seat}
    (first : P.ext i (x k))
    (path : Walk (cut G v).edge
      (fun a => P.owner a ≠ some i ∧ Two (P.start σ) (f A) (f C) a) (x k) b) :
    P.along σ i k b := by
  induction path with
  | start m => exact Walk.start ⟨first,m.2⟩
  | step _ e h ih =>
    exact Walk.step ih e ⟨P.extend_out (Walk.ends ih).1 (Reduction.undirect e) h.1,h.2⟩

theorem Setup.along_door (P : Setup G v x l f c) {k : Seat}
    (surface : Surface (cut G v).edge x fs)
    (gate : P.gateAt fs i a b) (path : P.along σ i k a) : P.door fs σ i a := by
  obtain ⟨next,ac⟩ := Walk.ends path
  refine ⟨next,?_,b,gate⟩
  exact (P.ad_two (P.actual_gate surface gate).1 σ).resolve_right fun d =>
    ac.elim (fun h => by exact nomatch P.chart.separate (d.symm.trans h))
      (fun h => by exact nomatch P.chart.separate (d.symm.trans h))

theorem Setup.from_both_local (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live (toggleAt i σ))
    (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (nz : P.outerSum fs σ i ≠ 0) :
    ∃ a b, P.door fs σ i a ∧ P.door fs σ i b ∧ P.along σ i p a ∧ P.along σ i s b ∧
      a ≠ b := by
  obtain ⟨h,d,_,edge,ev⟩ := P.outer_event surface nz
  obtain ⟨front,back⟩ := P.event_roots hs ht edge ev
  obtain ⟨a,e,ga,pa⟩ := P.prefix_gate surface links edge front
  obtain ⟨b,u,gb,pb⟩ := P.s_gate surface links edge back
  have fwd : P.along σ i p a := P.along_out (P.p_ext i)
    (Fixed.stay_inside pa (fun _ t => ⟨fun m => t.ends.1 ((tag_mem_iff i _).mp
      (P.owner_tag m).2),t.ends.2.1⟩))
  have rev : P.along σ i s b := by
    have h : P.along (toggleAt i (toggleAt i σ)) i s b := P.along_out (P.s_ext i)
      (Fixed.stay_inside pb (fun _ t => ⟨fun m => t.ends.1 ((tag_mem_iff i _).mp
        (P.owner_tag m).2),t.ends.2.2⟩))
    rwa [toggle_inverse] at h
  refine ⟨a,b,P.along_door surface ga fwd,P.along_door surface gb rev,fwd,rev,?_⟩
  intro eq
  subst b
  exact P.ac_disjoint hs (P.along_link fwd (fun _ _ => rfl))
    (P.along_link rev (fun _ _ => rfl))

theorem Setup.from_both (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (nz : P.outerSum fs σ i ≠ 0) :
    ∃ a b, P.door fs σ i a ∧ P.door fs σ i b ∧ P.along σ i p a ∧ P.along σ i s b ∧
      a ≠ b :=
  P.from_both_local (all σ) (all _) surface links nz

def Setup.twoDoors (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) :=
  ∃ a b, P.door fs σ i a ∧ P.door fs σ i b ∧ P.along σ i p a ∧ P.along σ i s b ∧
    a ≠ b ∧ ∀ u, P.door fs σ i u → u = a ∨ u = b

end Xinghan.Joint
