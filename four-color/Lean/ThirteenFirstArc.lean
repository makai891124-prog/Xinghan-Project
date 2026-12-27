import ThirteenTransit

/-!
# 只读实际经过的前五步

用 runRole 的 0、1、2、3、4 格。第 5 格与对齐后的到达色一致。
没有补造第六步，也不要求每一行还能再走五步。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube Stuck5 runRole runHit paletteAt)
open Xinghan.Twin (K)
open Xinghan.Ten (border Time Follows)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {M N S : List (V → Color)} {p₁ p₂ : V → Color}

abbrev Panel.departure (P : Panel G v x l f c) (Q : Panel G v x l f c') :=
  {d : V → Color // d ∈ P.traffic Q}

noncomputable def Panel.arcAt (_P : Panel G v x l f c) (d : V → Color) (a : V) (n : Time) :=
  runRole G v x f d n.val a

theorem Panel.five_data (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (ξ : P.departure Q) :
    P.legal ξ.val ∧ Stuck5 G v x f ξ.val ∧ mask (P.send ξ.val) = mask c' := by
  obtain ⟨m,k,n⟩ := (P.traffic_spec Q).mp ξ.property
  exact ⟨(P.space_spec.mp m).1,k,(Q.space_spec.mp n).2⟩

theorem Panel.five_arc (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (ξ : P.departure Q) (a : V) :
    firstArc (P.arcAt ξ.val a) ∧
    Roles.Step (P.arcAt ξ.val a 4) (P.arcAt ξ.val a 5) (runHit G v x f ξ.val 4 a) := by
  obtain ⟨k,jam,_⟩ := P.five_data Q ξ
  have z := Fixed.role5_step P.wheel k.1 (Twin.chart_of_same P.chart k.2) jam a
  exact ⟨⟨Ten.links (z 0 (by decide)),Ten.links (z 1 (by decide)),Ten.links (z 2 (by decide)),
    Ten.links (z 3 (by decide))⟩,z 4 (by decide)⟩

theorem Panel.five_ne (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (ξ : P.departure Q) (e : (cut G v).edge a b) (n : Time) (lt : n.val ≤ 5) :
    P.arcAt ξ.val a n ≠ P.arcAt ξ.val b n := by
  obtain ⟨k,jam,_⟩ := P.five_data Q ξ
  have z := Fixed.role5_spec P.wheel k.1 (Twin.chart_of_same P.chart k.2) jam n.val lt
  intro eq
  exact Fixed.run5_good k.1 x f n.val _ _ e
    ((z a).symm.trans ((congrArg (paletteAt f n.val) eq).trans (z b)))

theorem Panel.five_root (P : Panel G v x l f c) (Q : Panel G v x l f c')
    {η : Bits G v x l c'} (one : Stuck5 G v x f (Q.start η)) (ξ : P.departure Q) (mu : u ∈ l) :
    (Q.frame u).root ↔ runHit G v x f ξ.val 4 u := by
  obtain ⟨ok,jam,eq⟩ := P.five_data Q ξ
  have back : Reach (cut G v).edge c' (x Seat.r) u ↔
      Reach (cut G v).edge (P.send ξ.val) (x Seat.r) u := by unfold Reach mono; rw [eq]
  rw [Q.frame_root_of_five one mu,back,
    last_support P.wheel P.finite ok.1 (Twin.chart_of_same P.chart ok.2) P.pair jam]
  constructor
  · intro path
    have first : (Q.frame (x Seat.r)).a := ⟨η,
      (Twin.chart_of_same Q.chart (valid (pin := lanePin x l) Q.proper η).2.1).read Seat.r⟩
    have ne : mask (P.send ξ.val) (x Seat.r) ≠ (f B).1 := by
      rw [eq]
      exact Q.frame_ad.mp (.inl first)
    have mr := (P.finite.2 _ _ (P.wheel.edge Seat.r)).1
    change Walk (cut G v).edge (fun t => t ∈ l ∧ mask (P.send ξ.val) t ≠ (f B).1) (x Seat.r) u
    clear mu back
    induction path with
    | start => exact Walk.start ⟨mr,ne⟩
    | step path e _ ih =>
      have edge := e.elim (fun h => h.1) (fun h => (cut G v).symm h.1)
      exact ih.step (.inl edge) ⟨(P.finite.2 _ _ edge).2,fun z =>
        ih.ends.2 ((e.elim (fun t => t.2) (fun t => t.2.symm)).trans z)⟩
  intro path
  clear mu back
  induction path with
  | start => exact here _ _ _
  | step path edge on' ih =>
    exact ih.step (.inl ⟨Reduction.undirect edge,
      (Bool.eq_not_of_ne path.ends.2).trans (Bool.eq_not_of_ne on'.2).symm⟩) trivial

theorem firstArc.relations {w : Time → Ink} (h : firstArc w) :
    (w 2 = C ↔ w 0 = D) ∧ (w 4 = C ↔ w 2 = D) ∧
    (earlySide (w 0) → lateSide (w 4) → w 1 = A) ∧
    (¬earlySide (w 0) → ¬lateSide (w 4) → w 3 = A) := by
  have := Ink.options (w 0)
  have := Ink.options (w 1)
  have := Ink.options (w 3)
  simp only [firstArc,Follows,earlySide,lateSide] at *
  grind only

def Panel.someFive (P : Panel G v x l f c) := ∃ σ, Stuck5 G v x f (P.start σ)

theorem Panel.some_five (P : Panel G v x l f c) (Q : Panel G v x l f c')
    [h : Nonempty (P.departure Q)] : P.someFive := by
  obtain ⟨⟨d,m⟩⟩ := h
  obtain ⟨i,j,_⟩ := (P.traffic_spec Q).mp m
  obtain ⟨σ,rfl⟩ := P.space_code i
  exact ⟨σ,j⟩

theorem Panel.departure_nonempty (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (pos : 0 < (P.traffic Q).length) : Nonempty (P.departure Q) := by
  obtain ⟨d,i⟩ := List.exists_mem_of_length_pos pos
  exact ⟨⟨d,i⟩⟩

end Xinghan.Joint
