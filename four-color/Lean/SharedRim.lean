import CoherentJoint

/-!
# 同步的 AD 点能接到哪个边界点

初始 AD 点的十步时刻集避开 8 和 9。沿一条初始 AD 边，时刻 0 和 7
均各由恰好一个端点占用。它们是否同侧由整个 AD 分量共同决定。
在五个边界点中，满足同侧条件的 AD 点只有 r。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.Twin (K)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin)
open Xinghan.Ten (stamp Avoid Pair Clock)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u z : V}
  {σ : Bits G v x l c} {k : K G v x l c}

theorem ad_sync_edge {U W : Ten.Stamp} (pair : Pair U W) (a : Avoid U) (b : Avoid W) :
    (U 0 ↔ U 7) → (W 0 ↔ W 7) := by
  have zero : U 0 ∨ W 0 := by
    have cov : (U 8 ∨ U 9 ∨ U 0) ∨ (W 8 ∨ W 9 ∨ W 0) := pair.2 8
    exact cov.imp (fun e => (e.resolve_left a.1).resolve_left a.2)
      (fun e => (e.resolve_left b.1).resolve_left b.2)
  have seven : U 7 ∨ W 7 := by
    have cov : (U 7 ∨ U 8 ∨ U 9) ∨ (W 7 ∨ W 8 ∨ W 9) := pair.2 7
    exact cov.imp (fun e => e.resolve_right (not_or.mpr a))
      (fun e => e.resolve_right (not_or.mpr b))
  intro eq
  exact ⟨fun w0 => seven.resolve_left (fun u7 => pair.1 0 (eq.mpr u7) w0),
    fun w7 => zero.resolve_left (fun u0 => pair.1 7 (eq.mp u0) w7)⟩

theorem Setup.ad_clock (P : Setup G v x l f c) (h : P.live σ)
    (ad : mask c u ≠ (f B).1) (m : u ∈ l) :
    Clock (P.history σ u) ∧ Avoid (stamp (P.history σ u)) := by
  have no : P.owner u = none := ite_eq_right ad
  have clock := P.local_clock h (P.hole_empty σ no) m
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  have read : f (P.history σ u 0) = P.start σ u :=
    Fixed.role5_spec P.wheel s.1 ch h.1 0 (by decide) u
  have cb : (P.history σ u 0 = C ↔ stamp (P.history σ u) 8) ∧
      (P.history σ u 0 = B ↔ stamp (P.history σ u) 9) := clock.marks 8
  refine ⟨clock,fun hit => ad ?_,fun hit => ad ?_⟩
  · rw [cb.1.mpr hit] at read
    exact (congrArg Prod.fst read.symm).trans P.pair.symm
  · rw [cb.2.mpr hit] at read
    exact (congrArg Prod.fst read.symm : (P.start σ u).1 = (f B).1)

theorem Setup.ad_sync (P : Setup G v x l f c) (h : P.live σ)
    (ad : mask c u ≠ (f B).1)
    (sync : stamp (P.history σ u) 0 ↔ stamp (P.history σ u) 7)
    (way : Reach (cut G v).edge c u z) :
    stamp (P.history σ z) 0 ↔ stamp (P.history σ z) 7 := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch h.1
  have chd := Twin.chart_of_same ch sd
  induction way with
  | start => exact sync
  | step path e _ ih =>
    rename_i y t _
    have edge : (cut G v).edge y t :=
      e.elim (fun a => a.1) (fun a => (cut G v).symm a.1)
    have ay : mask c y ≠ (f B).1 := fun eq => ad ((mask_along path).trans eq)
    have yz : mask c y = mask c t := e.elim (fun a => a.2) (fun a => a.2.symm)
    have atT : mask c t ≠ (f B).1 := fun eq => ay (yz.trans eq)
    obtain ⟨my,mt⟩ := P.finite.2 _ _ edge
    obtain ⟨cy,by'⟩ := P.ad_clock h ay my
    obtain ⟨ct,bt⟩ := P.ad_clock h atT mt
    exact ad_sync_edge (cy.pair ct (Ten.tape_edge P.wheel s.1 ch h.1 hd chd h.2 edge))
      by' bt ih

theorem Setup.rim_link (P : Setup G v x l f c) (h : P.live σ)
    (ad : mask c u ≠ (f B).1) (m : u ∈ l)
    (sync : stamp (P.history σ u) 0 ↔ stamp (P.history σ u) 7) :
    (∃ k, tag (cut G v).edge (lanePin x l) c u = some k) ∨
      Reach (cut G v).edge c u (x Seat.r) := by
  by_cases free : Free (cut G v).edge (lanePin x l) c u
  · exact .inl ⟨⟨_,u,free,rfl⟩,by simp [tag,free]⟩
  apply Or.inr
  unfold Free at free
  obtain ⟨z,notfree⟩ := not_forall.mp free
  obtain ⟨path,pin⟩ := Classical.not_imp.mp notfree
  have mem : z ∈ l := by
    induction path with
    | start => exact m
    | step _ e _ _ =>
      exact e.elim (fun a => (P.finite.2 _ _ a.1).2) (fun a => (P.finite.2 _ _ a.1).1)
  obtain ⟨j,rfl⟩ := (not_not.mp pin).resolve_left (not_not.mpr mem)
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch h.1
  have chd := Twin.chart_of_same ch sd
  have eq := P.ad_sync h ad sync path
  have rim : stamp (P.history σ (x j)) = Ten.outer j := Ten.tape_rim P.wheel s.1 ch h.1 hd chd h.2 j
  rw [rim] at eq
  have outside : mask c (x j) ≠ (f B).1 := fun e => ad ((mask_along path).trans e)
  cases j with
  | p => simp [Ten.outer] at eq
  | q => exact (outside (congrArg Prod.fst (P.chart.read Seat.q))).elim
  | r => exact path
  | s => exact (outside ((congrArg Prod.fst (P.chart.read Seat.s)).trans P.pair.symm)).elim
  | t => simp [Ten.outer] at eq


theorem Setup.ad_key (P : Setup G v x l f c) (ad : mask c u ≠ (f B).1)
    (mark : tag (cut G v).edge (lanePin x l) c u = some k) :
    k ∉ P.bc ∧ ∀ τ, P.start (toggleAt k τ) u ≠ P.start τ u := by
  constructor
  · intro h
    obtain ⟨z,oz⟩ := P.bc_iff.mp h
    obtain ⟨eq,tz⟩ := P.owner_tag oz
    have hu := mem_of_tag mark
    have hz := mem_of_tag tz
    obtain ⟨j,_,e⟩ := k.property
    rw [e] at hu hz
    exact ad ((mask_along hu).symm.trans ((mask_along hz).trans eq))
  · intro τ h
    have eq := (P.bit_eq mark).mp h
    simp [toggleAt,ReturnOrder.set_at] at eq

theorem Setup.ad_two (P : Setup G v x l f c) (ad : mask c u ≠ (f B).1)
    (τ : Bits G v x l c) : P.start τ u = f A ∨ P.start τ u = f D := by
  obtain ⟨j,h⟩ := Fixed.named P.chart (P.start τ u)
  cases j with
  | A => exact .inl h.symm
  | B => exact (ad (congrArg Prod.fst h.symm : (P.start τ u).1 = (f B).1)).elim
  | C => exact (ad ((congrArg Prod.fst h.symm).trans P.pair.symm)).elim
  | D => exact .inr h.symm

theorem Setup.ad_swap (P : Setup G v x l f c) (ad : mask c u ≠ (f B).1)
    (mark : tag (cut G v).edge (lanePin x l) c u = some k) (τ : Bits G v x l c) :
    (P.start τ u = f A ∧ P.start (toggleAt k τ) u = f D) ∨
      (P.start τ u = f D ∧ P.start (toggleAt k τ) u = f A) := by
  have ne := (P.ad_key ad mark).2 τ
  rcases P.ad_two ad τ with a|d <;> rcases P.ad_two ad (toggleAt k τ) with aa|dd
  · exact (ne (aa.trans a.symm)).elim
  · exact .inl ⟨a,dd⟩
  · exact .inr ⟨d,aa⟩
  · exact (ne (dd.trans d.symm)).elim

end Xinghan.Joint
