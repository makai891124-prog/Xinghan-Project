import TenGateX

/-!
# 根命中丢失时，两份实现各有一条不可绕过的截集

在两个初始实现中分别从 p 和 s 走到同一顶点 b。
两段路的并连接 p、s，故每一条 q 到 t 的 BD 路都要和它相交。
同一实现中的 AC 和 BD 不相交，所以交点落在另一份实现的那段路上。
两份初色只在 i 内不同，这些交点全部属于 i。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two Link Walk switchAt)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit Stuck5 Good)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i : K G v x l c}

open Xinghan.Shadow.Seat
variable {u z y w g h : V}

variable {fs : List (Ten.Face V)}

theorem Setup.rim_no_cross (P : Setup G v x l f c) :
    Kempe.Noncrossing (cut G v).edge (x p) (x q) (x s) (x t) := by
  have a := P.wheel
  have nd : [x p,x q,x r,x s,x t].Nodup := a.rim.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨_,pr,ps,_⟩,⟨_,qs,qt⟩,⟨_,rt⟩,_⟩ := nd
  exact Reduction.five_noncrossing a.planar (a.spoke p) (a.spoke q) (a.spoke r)
    (a.spoke s) (a.spoke t) (a.ring p) (a.ring q) (a.ring r) (a.ring s) (a.ring t)
    pr ps qs qt rt

theorem Setup.cross_meet (P : Setup G v x l f c) {U T R : V → Prop}
    (left : Walk (cut G v).edge U (x p) b) (right : Walk (cut G v).edge T (x s) b)
    (block : Walk (cut G v).edge R (x q) (x t)) :
    ∃ u, (U u ∨ T u) ∧ R u := by
  have a : Walk (cut G v).edge (fun z => U z ∨ T z) (x p) b :=
    Fixed.stay_inside left (fun _ v => .inl v.ends)
  have k : Walk (cut G v).edge (fun z => U z ∨ T z) (x s) b :=
    Fixed.stay_inside right (fun _ v => .inr v.ends)
  exact byContradiction fun no => P.rim_no_cross
    ⟨_,_,a.append (Reduction.reverse_walk k),block,fun z m n => no ⟨z,m,n⟩⟩

theorem Setup.cross_distinct (P : Setup G v x l f c)
    (ac : Two (P.start σ) (f A) (f C) u) (bd : Two (P.start τ) (f B) (f D) u) :
    P.start σ u ≠ P.start τ u := by
  intro eq
  rcases ac with au|au <;> rcases bd with bu|bu <;>
    exact nomatch P.chart.separate (au.symm.trans (eq.trans bu))

theorem Setup.cross_changed (P : Setup G v x l f c)
    (mi : i ∈ P.bc) (source : ∀ z, P.start σ z ≠ P.start τ z ↔ i.val z)
    (ac : Two (P.start σ) (f A) (f C) u) (bd : Two (P.start τ) (f B) (f D) u) :
    i.val u ∧ P.start σ u = f C ∧ P.start τ u = f B := by
  have mem := (source u).mp (P.cross_distinct ac bd)
  have bit := P.bc_member mi mem
  have either (ρ : Bits G v x l c) : P.start ρ u = f B ∨ P.start ρ u = f C :=
    Fixed.two_in_one_bit _ _ _ (fun h => nomatch P.chart.separate h) P.pair
      ((congrFun (valid (pin := lanePin x l) P.proper ρ).2.2 u).trans bit)
  refine ⟨mem,(either σ).resolve_left ?_,(either τ).resolve_right ?_⟩
  · intro e
    rcases ac with p|p <;> exact nomatch P.chart.separate (e.symm.trans p)
  · intro e
    rcases bd with p|p <;> exact nomatch P.chart.separate (e.symm.trans p)

theorem Setup.bd_walk (P : Setup G v x l f c) (hs : P.live σ) :
    Link (cut G v).edge (P.start σ) (f B) (f D) (x q) (x t) := by
  have way : Link (cut G v).edge (P.start σ) (P.start σ (x q)) (P.start σ (x t))
      (x q) (x t) := (hs.1 0 (by decide)).2.1
  have ch := Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper σ).2.1
  rw [show P.start σ (x q) = f B from ch.read q,
    show P.start σ (x t) = f D from ch.read t] at way
  exact way

theorem Setup.dual_root (P : Setup G v x l f c) (hs : P.live σ)
    (mem : b ∈ l) (ac : Two (P.start σ) (f A) (f C) b)
    (miss : ¬ runHit G v x f (P.start σ) 0 b) :
    Link (cut G v).edge (P.start σ) (f A) (f C) (x s) b := by
  have ne : (f A).1 ≠ (f C).1 := by
    intro eq
    rcases Fixed.two_in_one_bit (f B) (f C) (f A) (fun h => nomatch P.chart.separate h)
      P.pair (eq.trans P.pair.symm) with h|h <;> exact nomatch P.chart.separate h
  obtain ⟨j,path⟩ := P.start_pinned hs _ _ ne b mem ac
  have ch := Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper σ).2.1
  have last := path.ends
  have read : P.start σ (x j) = f (Shadow.raw j) := by
    have k := ch.read j
    cases j <;> exact k
  have allowed := last.imp (fun h => ch.separate (read.symm.trans h))
      (fun h => ch.separate (read.symm.trans h))
  have back := Reduction.reverse_walk path
  cases j with
  | p => exact (miss back).elim
  | q => simp [Shadow.raw] at allowed
  | r =>
    have start : Link (cut G v).edge (P.start σ) (f A) (f C) (x s) (x r) :=
      (Walk.start (x := x s) (.inr (ch.read s))).step (.inr (P.wheel.edge r)) (.inl (ch.read r))
    exact start.append back
  | s => exact back
  | t => simp [Shadow.raw] at allowed

def Setup.bdThrough (P : Setup G v x l f c) (σ : Bits G v x l c) (W : V → Prop) :=
  Walk (cut G v).edge (fun z => W z ∧ Two (P.start σ) (f B) (f D) z) (x q) (x t)

def Setup.acThrough (P : Setup G v x l f c) (σ : Bits G v x l c)
    (j : Seat) (b : V) (U : V → Prop) :=
  Walk (cut G v).edge (fun z => U z ∧ Two (P.start σ) (f A) (f C) z) (x j) b

/-- 任取两段 AC 路所在的顶点集合和两份 BD 路所在的顶点集合。
    在不同起点交叠的路必在分量 i 中交换 B、C 两色，且交点互异。 -/
theorem Setup.cross_trap (P : Setup G v x l f c) {U T R S : V → Prop}
    (mi : i ∈ P.bc) (source : ∀ z, P.start σ z ≠ P.start τ z ↔ i.val z)
    (left : P.acThrough σ p b U) (right : P.acThrough τ s b T)
    (old : P.bdThrough σ R) (new : P.bdThrough τ S) :
    ∃ y z, y ≠ z ∧ i.val y ∧ i.val z ∧ U y ∧ S y ∧ T z ∧ R z ∧
      P.start σ y = f C ∧ P.start τ y = f B ∧ P.start σ z = f B ∧ P.start τ z = f C := by
  obtain ⟨y,hy,sy,by'⟩ := P.cross_meet left right new
  obtain ⟨z,hz,rz,bz⟩ := P.cross_meet left right old
  obtain ⟨uy,ay⟩ := hy.resolve_right (fun k => P.cross_distinct k.2 by' rfl)
  obtain ⟨tz,az⟩ := hz.resolve_left (fun k => P.cross_distinct k.2 bz rfl)
  obtain ⟨my,cy,dy⟩ := P.cross_changed mi source ay by'
  obtain ⟨mz,cz,dz⟩ := P.cross_changed mi
    (σ := τ) (τ := σ) (fun u => ne_comm.trans (source u)) az bz
  refine ⟨y,z,?_,my,mz,uy,sy,tz,rz,cy,dy,dz,cz⟩
  rintro rfl
  exact nomatch P.chart.separate (cy.symm.trans dz)

/-- 任取一条 BD 路，只要它避开 i，翻动 i 就不能使一个仍属于 AC 的点失去命中。 -/
theorem Setup.stable_by_bd (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (mi : i ∈ P.bc) (source : ∀ z, P.start σ z ≠ P.start τ z ↔ i.val z)
    (off : P.bdThrough σ (fun u => ¬ i.val u) ∨ P.bdThrough τ (fun u => ¬ i.val u))
    (mem : b ∈ l) (ac : Two (P.start τ) (f A) (f C) b)
    (hit : runHit G v x f (P.start σ) 0 b) : runHit G v x f (P.start τ) 0 b := by
  apply byContradiction
  intro miss
  have left : P.acThrough σ p b (fun _ => True) :=
    Fixed.stay_inside hit (fun _ h => ⟨trivial,h.ends⟩)
  have right : P.acThrough τ s b (fun _ => True) :=
    Fixed.stay_inside (P.dual_root ht mem ac miss) (fun _ h => ⟨trivial,h.ends⟩)
  have plain {ρ} (h : P.live ρ) : P.bdThrough ρ (fun _ => True) :=
    Fixed.stay_inside (P.bd_walk h) (fun _ m => ⟨trivial,m.ends⟩)
  rcases off with way|way
  · obtain ⟨_,_,_,_,mz,_,_,_,nz,_⟩ := P.cross_trap mi source left right way (plain ht)
    exact nz mz
  · obtain ⟨_,_,_,my,_,_,ny,_⟩ := P.cross_trap mi source left right (plain hs) way
    exact ny my

/-- 第一位同块的两种初始实现只在 i 内不同。一个异侧事件若能保留受阻，
    就给出 p 和 s 两个根分别到同一门的路。 -/
theorem Setup.event_roots (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live (toggleAt i σ))
    (edge : P.collar i b d) (ev : P.moveEvent σ d b) :
    Link (cut G v).edge (P.start σ) (f A) (f C) (x p) b ∧
    Link (cut G v).edge (P.start (toggleAt i σ)) (f A) (f C) (x s) b := by
  obtain ⟨found,lost⟩ := P.lost_opening hs ht edge ev.2.2.2 ev.2.1 ev.1
  obtain ⟨u,own,_⟩ := edge.2.2.2
  have mi := P.bc_iff.mpr ⟨u,own⟩
  have eq : P.start σ b = P.start (toggleAt i σ) b :=
    byContradiction fun ne => edge.1 (P.bc_member mi ((P.single_source (i := i)
      (fun _ n => (ReturnOrder.set_off _ _ n).symm)
      (by simp [ReturnOrder.set_at]) b).mp ne))
  have ac : Two (P.start σ) (f A) (f C) b := found.ends
  unfold Two at ac
  rw [eq] at ac
  exact ⟨found,P.dual_root ht (P.finite.2 _ _ edge.2.2.1).1 ac lost⟩

theorem Setup.event_bd (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live (toggleAt i σ))
    (edge : P.collar i b d) (ev : P.moveEvent σ d b)
    {R S : V → Prop} (old : P.bdThrough σ R) (new : P.bdThrough (toggleAt i σ) S) :
    ∃ y z, y ≠ z ∧ i.val y ∧ i.val z ∧ S y ∧ R z ∧
      P.start σ y = f C ∧ P.start σ z = f B ∧
      runHit G v x f (P.start σ) 0 y ∧ ¬ runHit G v x f (P.start (toggleAt i σ)) 0 z := by
  obtain ⟨left,right⟩ := P.event_roots hs ht edge ev
  obtain ⟨u,own,_⟩ := edge.2.2.2
  have mi := P.bc_iff.mpr ⟨u,own⟩
  have a : P.acThrough σ p b (runHit G v x f (P.start σ) 0) :=
    Fixed.stay_inside left (fun _ h => ⟨h,h.ends⟩)
  have k : P.acThrough (toggleAt i σ) s b
      (Link (cut G v).edge (P.start (toggleAt i σ)) (f A) (f C) (x s)) :=
    Fixed.stay_inside right (fun _ h => ⟨h,h.ends⟩)
  have src : ∀ w, P.start σ w ≠ P.start (toggleAt i σ) w ↔ i.val w :=
    P.single_source (fun _ n => (ReturnOrder.set_off _ _ n).symm)
      (by simp [toggleAt,ReturnOrder.set_at])
  obtain ⟨y,z,ne,my,mz,hit,sy,zs,rz,cy,_,bz,_⟩ := P.cross_trap mi src a k old new
  refine ⟨y,z,ne,my,mz,sy,rz,cy,bz,hit,?_⟩
  intro zhit
  have zpath : Link (cut G v).edge (P.start (toggleAt i σ)) (f A) (f C) (x p) z := zhit
  have full := zpath.append (Reduction.reverse_walk zs)
  obtain ⟨w,hw,bw⟩ := P.cross_meet full
    (Walk.start (x := x s) full.ends) (P.bd_walk ht)
  exact P.cross_distinct (hw.elim id id) bw rfl

/-- 对两份受阻实现，只需任取一侧的一条避开 i 的 BD 阻挡路，
    即可消去任意长度的全异侧净量。 -/
theorem Setup.opposed_bd_zero (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live (toggleAt i σ))
    (surface : Surface (cut G v).edge x fs) (op : P.opposed fs σ i)
    (off : P.bdThrough σ (fun u => ¬ i.val u) ∨
      P.bdThrough (toggleAt i σ) (fun u => ¬ i.val u)) :
    P.net fs σ i = 0 := by
  apply byContradiction
  intro nz
  obtain ⟨b,d,gate,event⟩ := P.flow_event hs surface op nz
  have edge := (P.opposed_gate hs surface op gate).1
  have plain {ρ} (h : P.live ρ) : P.bdThrough ρ (fun _ => True) :=
    Fixed.stay_inside (P.bd_walk h) (fun _ m => ⟨trivial,m.ends⟩)
  rcases off with way|way
  · obtain ⟨_,_,_,_,mz,_,no,_⟩ := P.event_bd hs ht edge event way (plain ht)
    exact no mz
  · obtain ⟨_,_,_,my,_,no,_⟩ := P.event_bd hs ht edge event (plain hs) way
    exact no my

theorem Setup.joined_bd_zero (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live (toggleAt i σ))
    (surface : Surface (cut G v).edge x fs) (join : P.joined fs i)
    (off : P.bdThrough σ (fun u => ¬ i.val u) ∨
      P.bdThrough (toggleAt i σ) (fun u => ¬ i.val u)) :
    P.net fs σ i = 0 := by
  rcases P.joined_cases hs surface join with same|op
  · exact P.synced_zero hs surface same
  · exact P.opposed_bd_zero hs ht surface op off

end Xinghan.Joint
