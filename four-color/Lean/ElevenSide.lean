import TenDivide

/-!
# 一条固定的 BC 阻挡路隔开两类能连到边界的第三点

同一自由 BC 分量的不同顶点之间始终能走一段无固定点的路。
若两侧都有到边界的 AD 路，则可接成一条避开 q 到 s 的阻挡路的 r 到 t 路。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Shadow.Seat
open Xinghan.Kempe (Walk Link Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b y z u w : V}
  {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

def Setup.passable (_P : Setup G v x l f c) (u : V) :=
  mask c u ≠ (f B).1 ∨ tag (cut G v).edge (lanePin x l) c u ≠ none

theorem Setup.locked_bc_path (P : Setup G v x l f c) (hs : P.live σ) :
    Walk (cut G v).edge (fun u => ¬ P.passable u) (x q) (x s) := by
  have way : Link (cut G v).edge (P.start σ) (P.start σ (x q)) (P.start σ (x s))
      (x q) (x s) := (hs.1 0 (by decide)).1
  have ch := Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper σ).2.1
  rw [show P.start σ (x q) = f B from ch.read q,
    show P.start σ (x s) = f C from ch.read s] at way
  have bit {j} (h : Kempe.Two (P.start σ) (f B) (f C) j) : mask c j = (f B).1 :=
    (congrFun (valid (pin := lanePin x l) P.proper σ).2.2 j).symm.trans
      (h.elim (fun e => congrArg Prod.fst e) (fun e => (congrArg Prod.fst e).trans P.pair.symm))
  have path {j} (h : Link (cut G v).edge (P.start σ) (f B) (f C) (x q) j) :
      Reach (cut G v).edge c (x q) j := by
    induction h with
    | start => exact here _ _ _
    | step path e m ih =>
      exact ih.step (.inl ⟨Reduction.undirect e,(bit path.ends).trans (bit m).symm⟩) trivial
  apply Fixed.stay_inside way
  intro j t
  have fix : tag (cut G v).edge (lanePin x l) c (x q) = none :=
    tag_pin _ _ (.inr ⟨q,rfl⟩)
  exact not_or.mpr ⟨not_not.mpr (bit t.ends),not_not.mpr ((tag_eq _ (path t)).symm.trans fix)⟩

theorem Setup.rim_barrier (P : Setup G v x l f c) (hs : P.live σ) :
    ¬ Walk (cut G v).edge P.passable (x r) (x t) := by
  intro bad
  have a := P.wheel
  have nd : [x p,x q,x r,x s,x t].Nodup := a.rim.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨_,pr,ps,_⟩,⟨_,qs,qt⟩,⟨_,rt⟩,_⟩ := nd
  exact (Reduction.five_noncrossing_both a.planar (a.spoke p) (a.spoke q) (a.spoke r)
    (a.spoke s) (a.spoke t) (a.ring p) (a.ring q) (a.ring r) (a.ring s) (a.ring t)
    pr ps qs qt rt).2 ⟨_,_,P.locked_bc_path hs,bad,fun _ m => m⟩

theorem Setup.pass_reach (P : Setup G v x l f c) (m : P.passable a)
    (way : Reach (cut G v).edge c a b) : Walk (cut G v).edge P.passable a b := by
  induction way with
  | start => exact .start m
  | @step y z path e _ ih =>
    have yz : (cut G v).edge y z := e.elim (fun h => h.1) (fun h => (cut G v).symm h.1)
    apply ih.step (.inl yz)
    have h := path.step e trivial
    unfold Setup.passable
    rw [← mask_along h,← tag_eq (lanePin x l) h]
    exact m

theorem Setup.pass_inside (P : Setup G v x l f c) (my : P.owner y = some i)
    (mz : P.owner z = some i) : Walk (cut G v).edge P.passable y z := by
  have py := (P.owner_tag my).2
  have pz := (P.owner_tag mz).2
  have a := (tag_mem_iff i y).mp py
  have b := (tag_mem_iff i z).mp pz
  obtain ⟨o,_,e⟩ := i.property
  rw [e] at a b
  exact P.pass_reach (.inr (by rw [py]; simp)) ((Reduction.reverse_walk a).append b)

def Setup.rSide (P : Setup G v x l f c) (u : V) :=
  Walk (cut G v).edge P.passable (x r) u

theorem Setup.region_same (P : Setup G v x l f c)
    (h : Walk (cut G v).edge P.passable u w) : P.rSide u ↔ P.rSide w :=
  ⟨fun k => Walk.append k h,fun k => Walk.append k (Reduction.reverse_walk h)⟩

theorem Setup.side_locked (P : Setup G v x l f c) (hs : P.live σ)
    (ad : mask c u ≠ (f B).1) (m : u ∈ l)
    (pin : tag (cut G v).edge (lanePin x l) c u = none) :
    P.alignedAt σ u ↔ P.rSide u := by
  constructor
  · intro h
    rcases P.rim_link hs ad m h with ⟨k,m⟩|way
    · simp [pin] at m
    exact Reduction.reverse_walk (P.pass_reach (.inl ad) way)
  intro hu
  have free : ¬ Free (cut G v).edge (lanePin x l) c u := by
    intro h
    simp [tag,h] at pin
  unfold Free at free
  obtain ⟨d,h⟩ := not_forall.mp free
  obtain ⟨path,pin⟩ := Classical.not_imp.mp h
  have mem : d ∈ l := by
    induction path with
    | start => exact m
    | step _ e _ _ =>
      exact e.elim (fun a => (P.finite.2 _ _ a.1).2) (fun a => (P.finite.2 _ _ a.1).1)
  obtain ⟨j,rfl⟩ := (not_not.mp pin).resolve_left (not_not.mpr mem)
  have outside : mask c (x j) ≠ (f B).1 := fun e => ad ((mask_along path).trans e)
  have reach := Walk.append hu (P.pass_reach (.inl ad) path)
  cases j with
  | p =>
    have tt : (cut G v).edge (x t) (x p) := P.wheel.edge t
    have adt : mask c (x t) ≠ (f B).1 := by
      intro e
      have m := (congrArg Prod.fst (P.chart.read t)).symm.trans e
      rcases Fixed.two_in_one_bit (f B) (f C) (f D) (fun e => nomatch P.chart.separate e)
        P.pair m with e|e <;> exact nomatch P.chart.separate e
    exact (P.rim_barrier hs (reach.step (.inr tt) (.inl adt))).elim
  | q => exact (outside (congrArg Prod.fst (P.chart.read q))).elim
  | s => exact (outside ((congrArg Prod.fst (P.chart.read s)).trans P.pair.symm)).elim
  | t => exact (P.rim_barrier hs reach).elim
  | r =>
    have s := valid (pin := lanePin x l) P.proper σ
    have ch := Twin.chart_of_same P.chart s.2.1
    obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch hs.1
    have rim : Ten.stamp (P.history σ (x Seat.r)) = Ten.outer Seat.r :=
      Ten.tape_rim P.wheel s.1 ch hs.1 hd (Twin.chart_of_same ch sd) hs.2 Seat.r
    have sync : P.alignedAt σ (x Seat.r) := by unfold Setup.alignedAt; rw [rim]; simp [Ten.outer]
    exact P.ad_sync hs outside sync (Reduction.reverse_walk path)

theorem Setup.side_exclusion (P : Setup G v x l f c) (hs : P.live σ)
    (my : P.owner y = some i) (mz : P.owner z = some i)
    (ya : (cut G v).edge y a) (zb : (cut G v).edge z b)
    (ad : mask c a ≠ (f B).1) (bd : mask c b ≠ (f B).1)
    (ra : Reach (cut G v).edge c a (x Seat.r)) (off : ¬ P.alignedAt σ b) :
    ∃ k, tag (cut G v).edge (lanePin x l) c b = some k := by
  have chain := ((Reduction.reverse_walk (P.pass_reach (.inl ad) ra)).step
    (.inr ya) (P.pass_inside my mz).begins).append (P.pass_inside my mz)
  have reach : P.rSide b := chain.step (.inl zb) (.inl bd)
  cases mark : tag (cut G v).edge (lanePin x l) c b with
  | none => exact (off ((P.side_locked hs bd (P.finite.2 _ _ zb).2 mark).mpr reach)).elim
  | some k => exact ⟨k,rfl⟩

end Xinghan.Joint
