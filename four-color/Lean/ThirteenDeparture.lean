import ThirteenLanding

/-! 按实际出发和到达的两列读时间。两端都允许只观察到部分取值。 -/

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

variable {X Y : V → Frame}

theorem Panel.dep_zero (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (g : P.takeoff Q X) (u : V) (k : Ink) :
    (X u).fieldAt k ↔ ∃ ξ : P.departure Q, P.arcAt ξ.val u 0 = k := by
  have read (ξ : P.departure Q) : f (P.arcAt ξ.val u 0) = ξ.val u :=
    let d := P.five_data Q ξ
    Fixed.role5_spec P.wheel d.1.1 (Twin.chart_of_same P.chart d.1.2) d.2.1 0 (by decide) u
  rw [g u k]
  constructor
  · rintro ⟨d,m,r⟩
    exact ⟨⟨d,m⟩,P.chart.separate ((read ⟨d,m⟩).trans r)⟩
  rintro ⟨ξ,t⟩
  exact ⟨_,ξ.property,(read ξ).symm.trans (congrArg f t)⟩

theorem Panel.dep_four (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (h : P.land Q Y) (m : u ∈ l) :
    ((Y u).prevA ↔ ∃ ξ : P.departure Q, P.arcAt ξ.val u 4 = A) ∧
    ((Y u).prevC ↔ ∃ ξ : P.departure Q, P.arcAt ξ.val u 4 = C) ∧
    ((Y u).c ↔ ∃ ξ : P.departure Q, P.arcAt ξ.val u 4 = B) ∧
    ((Y u).b ↔ ∃ ξ : P.departure Q, P.arcAt ξ.val u 4 = D) := by
  obtain ⟨η,one⟩ := h.1
  have mid (ξ : P.departure Q) := (h.2.1 u).trans (P.five_root Q one ξ m)
  have choice (ξ : P.departure Q) := previous_two (P.five_arc Q ξ u).2
  have get (k : Ink) : (Y u).fieldAt k ↔ ∃ ξ : P.departure Q, P.arcAt ξ.val u 5 = k := by
    have read (ξ : P.departure Q) : P.send ξ.val u = f (P.arcAt ξ.val u 5) := by
      rw [send,back5,ite_eq_left m]
      rfl
    rw [h.2.2 u k]
    constructor
    · rintro ⟨d,t,r⟩
      obtain ⟨a,i,rfl⟩ := List.mem_map.mp t
      exact ⟨⟨a,i⟩,Q.chart.separate ((read ⟨a,i⟩).symm.trans r)⟩
    rintro ⟨ξ,t⟩
    exact ⟨_,List.mem_map.mpr ⟨_,ξ.property,rfl⟩,(read ξ).trans (congrArg f t)⟩
  have ma : (Y u).a ↔ ∃ ξ : P.departure Q, P.arcAt ξ.val u 5 = A := get A
  have md : (Y u).d ↔ ∃ ξ : P.departure Q, P.arcAt ξ.val u 5 = D := get D
  have mb : (Y u).b ↔ ∃ ξ : P.departure Q, P.arcAt ξ.val u 5 = B := get B
  have mc : (Y u).c ↔ ∃ ξ : P.departure Q, P.arcAt ξ.val u 5 = C := get C
  unfold Frame.prevA Frame.prevC
  rw [ma,md,mc,mb]
  refine ⟨?_,?_,exists_congr fun ξ => (Ten.links (P.five_arc Q ξ u).2).2,
    exists_congr fun ξ => (Ten.links (P.five_arc Q ξ u).2).1⟩
  · constructor
    · rintro (⟨⟨ξ,e⟩,h⟩|⟨⟨ξ,e⟩,h⟩)
      · exact ⟨ξ,(choice ξ).1.mpr (.inl ⟨e,(mid ξ).mp h⟩)⟩
      · exact ⟨ξ,(choice ξ).1.mpr (.inr ⟨e,mt (mid ξ).mpr h⟩)⟩
    rintro ⟨ξ,e⟩
    rcases (choice ξ).1.mp e with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨⟨ξ,a⟩,(mid ξ).mpr b⟩
    · exact .inr ⟨⟨ξ,a⟩,mt (mid ξ).mp b⟩
  constructor
  · rintro (⟨⟨ξ,e⟩,h⟩|⟨⟨ξ,e⟩,h⟩)
    · exact ⟨ξ,(choice ξ).2.mpr (.inl ⟨e,mt (mid ξ).mpr h⟩)⟩
    · exact ⟨ξ,(choice ξ).2.mpr (.inr ⟨e,(mid ξ).mp h⟩)⟩
  rintro ⟨ξ,e⟩
  rcases (choice ξ).2.mp e with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨⟨ξ,a⟩,mt (mid ξ).mp b⟩
  · exact .inr ⟨⟨ξ,a⟩,(mid ξ).mpr b⟩

theorem Panel.dep_early (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (g : P.takeoff Q X) (a : V) :
    ((X a).ac ↔ ∃ ξ : P.departure Q, earlySide (P.arcAt ξ.val a 0)) ∧
    ((X a).bd ↔ ∃ ξ : P.departure Q, ¬earlySide (P.arcAt ξ.val a 0)) ∧
    ((X a).d ↔ ∃ ξ : P.departure Q, P.arcAt ξ.val a 0 = D) ∧
    ((X a).nonD ↔ ∃ ξ : P.departure Q, P.arcAt ξ.val a 0 ≠ D) := by
  have last (k : Ink) : k ≠ D ↔ (k = A ∨ k = C) ∨ k = B := by cases k <;> simp
  simp only [early_other]
  have ma : (X a).a ↔ ∃ ξ : P.departure Q, P.arcAt ξ.val a 0 = A := P.dep_zero Q g a A
  have mb : (X a).b ↔ ∃ ξ : P.departure Q, P.arcAt ξ.val a 0 = B := P.dep_zero Q g a B
  have mc : (X a).c ↔ ∃ ξ : P.departure Q, P.arcAt ξ.val a 0 = C := P.dep_zero Q g a C
  have md : (X a).d ↔ ∃ ξ : P.departure Q, P.arcAt ξ.val a 0 = D := P.dep_zero Q g a D
  simp only [Frame.nonD,Frame.ac,Frame.bd,ma,mb,mc,md,and_true,
    earlySide,last,exists_or]

theorem Panel.dep_late (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (h : P.land Q Y) (m : a ∈ l) :
    ((Y a).prevBC ↔ ∃ ξ : P.departure Q, lateSide (P.arcAt ξ.val a 4)) ∧
    ((Y a).prevAD ↔ ∃ ξ : P.departure Q, ¬lateSide (P.arcAt ξ.val a 4)) ∧
    ((Y a).prevC ↔ ∃ ξ : P.departure Q, P.arcAt ξ.val a 4 = C) ∧
    ((Y a).prevNonC ↔ ∃ ξ : P.departure Q, P.arcAt ξ.val a 4 ≠ C) := by
  obtain ⟨va,vc,vb,vd⟩ := P.dep_four Q h m
  have last (k : Ink) : k ≠ C ↔ k = A ∨ k = D ∨ k = B := by cases k <;> simp
  simp only [late_other]
  simp only [Frame.prevBC,Frame.prevAD,Frame.prevNonC,Frame.bc,va,vc,vb,vd,
    lateSide,last,exists_or]
  grind only


end Xinghan.Joint
