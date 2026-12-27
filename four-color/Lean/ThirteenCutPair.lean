import ThirteenTravel

/-!
# 在一条 BC 位的两半上逐点读取

同一标签内沿同组边传播。标签外通过只设置这一位，保留每次单点
取色的见证。后一结论不声称可以把不同顶点的见证任意拼接。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} [Nonempty α] {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}


variable {p₀ q₀ : Bool}

def Panel.onBit (_ : Panel G v x l f c) (j : K G v x l c) (a : V) :=
  tag (cut G v).edge (lanePin x l) c a = some j

def Panel.outBC (P : Panel G v x l f c) (j : K G v x l c) :=
  ∀ a, P.onBit j a → (P.frame a).bc ∧ ¬P.rSide a

def Panel.rowSet (_ : Panel G v x l f c) (j : K G v x l c) (p₀ : Bool)
    (φ : α → Bits G v x l c) := ∀ σ, σ j = p₀ ↔ ∃ i, φ i = σ

def Panel.cutPair (P : Panel G v x l f c) (j : K G v x l c)
    (φ ψ : α → Bits G v x l c) :=
  P.outBC j ∧ ∃ p₀ q₀, p₀ ≠ q₀ ∧ P.rowSet j p₀ φ ∧ P.rowSet j q₀ ψ

theorem Panel.out_of_one (P : Panel G v x l f c) (tagged : P.onBit j a)
    (bc : (P.frame a).bc) (out : ¬P.rSide a) : P.outBC j := by
  intro b hb
  have l := mem_of_tag tagged
  have m := mem_of_tag hb
  obtain ⟨_,_,h⟩ := j.property
  rw [h] at l m
  have r : Reach (cut G v).edge c a b := (Reduction.reverse_walk l).append m
  exact ⟨P.frame_bc.mpr ((mask_along r).symm.trans (P.frame_bc.mp bc)),
    fun t => out ((P.region_same (P.pass_reach (.inr (by rw [show tag _ _ _ _ = _ from tagged]; simp)) r)).mpr t)⟩

omit [Nonempty α] in
theorem Panel.row_off (P : Panel G v x l f c) (h : P.rowSet j p₀ φ)
    (off : ¬ P.onBit j u) : P.part φ u = P.frame u := by
  have get (k : Ink) : (∃ i, P.start (φ i) u = f k) ↔ P.can u k := by
    refine ⟨fun ⟨i,t⟩ => ⟨φ i,t⟩,?_⟩
    rintro ⟨σ,r⟩
    obtain ⟨i,e⟩ := (h _).mp (ReturnOrder.set_at j p₀ σ)
    refine ⟨i,?_⟩
    rw [e,← r]
    cases t : tag (cut G v).edge (lanePin x l) c u with
    | none => simp [start,realize,t,BitFiber.read]
    | some k =>
      have ne : k ≠ j := fun w => off (w ▸ t)
      exact (P.at_tag t _ _).mpr (ReturnOrder.set_off _ _ ne)
  exact Frame.expand ⟨get A,get B,get C,get D,Iff.rfl⟩

omit [Nonempty α] in
theorem Panel.row_eq (P : Panel G v x l f c) (h : P.rowSet j p₀ φ) (i : α) :
    φ i j = p₀ := (h _).mpr ⟨i,rfl⟩

omit [Nonempty α] in
theorem Panel.row_const (P : Panel G v x l f c) (h : P.rowSet j p₀ φ)
    (on : P.onBit j u) (i k : α) : P.start (φ i) u = P.start (φ k) u :=
  (P.at_tag on _ _).mpr ((P.row_eq h i).trans (P.row_eq h k).symm)

omit [Nonempty α] in
theorem Panel.row_root (P : Panel G v x l f c) (o : P.outBC j)
    (h : P.rowSet j p₀ φ) : P.unmovedAD φ := by
  intro u
  by_cases t : P.onBit j u
  · have n := (o _ t).2
    simp only [Frame.root,part,frame,n,false_and]
  rw [P.row_off h t]

theorem Panel.row_marked (P : Panel G v x l f c) (k : P.cutPair j φ ψ)
    (t : P.onBit j u) :
    ((P.part φ u).lb ∧ (P.part ψ u).lc) ∨ ((P.part φ u).lc ∧ (P.part ψ u).lb) := by
  obtain ⟨o,p₀,q₀,ne,g,h⟩ := k
  let i : α := Classical.choice inferInstance
  have diff : P.start (φ i) u ≠ P.start (ψ i) u := by
    rw [ne_eq,P.at_tag t,P.row_eq g i,P.row_eq h i]
    exact ne
  have eq := P.frame_bc.mp (o _ t).1
  have diff' : f B ≠ f C := fun z => nomatch P.chart.separate z
  have left (k : Ink) : (∃ s, P.start (φ s) u = f k) ↔ P.start (φ i) u = f k :=
    ⟨fun ⟨s,m⟩ => (P.row_const g t i s).trans m,fun m => ⟨i,m⟩⟩
  have right (k : Ink) : (∃ s, P.start (ψ s) u = f k) ↔ P.start (ψ i) u = f k :=
    ⟨fun ⟨s,m⟩ => (P.row_const h t i s).trans m,fun m => ⟨i,m⟩⟩
  have := P.bc_two eq (φ i)
  have := P.bc_two eq (ψ i)
  simp only [Frame.lb,Frame.lc,part,left,right]
  grind only

theorem Panel.adjacent_row (P : Panel G v x l f c) (o : P.outBC j)
    (t : P.onBit j a) (e : (cut G v).edge a b) :
    P.onBit j b ∨ (P.frame b).ad ∧ ¬P.rSide b := by
  obtain ⟨bc,n⟩ := o _ t
  by_cases s : mask c b = (f B).1
  · have way : Reach (cut G v).edge c a b :=
      (here _ _ _).step (.inl ⟨e,(P.frame_bc.mp bc).trans s.symm⟩) trivial
    exact .inl ((tag_eq (lanePin x l) way).symm.trans t)
  have ps : P.passable a := .inr (fun eq => by unfold onBit at t; rw [t] at eq; cases eq)
  exact .inr ⟨P.frame_ad.mpr s,fun r =>
    n ((P.region_same ((Kempe.Walk.start ps).step (.inl e) (.inl s))).mpr r)⟩

end Xinghan.Joint
