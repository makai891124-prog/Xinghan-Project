import ThirteenChord

/-! 从共用的逐点记录得到三角面上的有符号等式。 -/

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
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}

def Panel.ended (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j : K G v x l c) (φ : α → Bits G v x l c) (a b d : V) :=
  (P.slice Q φ a).endsAt (P.slice Q φ b) (P.slice Q φ d) ∧ P.onBit j d

def Panel.sink (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j : K G v x l c) (φ : α → Bits G v x l c) (a b d : V) :=
  P.ended Q j φ a b d ∨ P.ended Q j φ b d a ∨ P.ended Q j φ d a b

noncomputable def Panel.spin (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j : K G v x l c) (φ : α → Bits G v x l c) (a b d : V) :=
  P.chord Q j φ a b + P.chord Q j φ b d + P.chord Q j φ d a

theorem Panel.spin_far (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬ DoubleUse G v) (go : P.bothSteps Q ι κ id) (cutting : P.cutPair j ι κ)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a)
    (ma : ¬ P.onBit j a) (mb : ¬ P.onBit j b) (md : ¬ P.onBit j d) :
    P.spin Q j ι a b d = 0 := by
  obtain ⟨o,_,_,_,g,h⟩ := cutting
  have eq {u : V} (m : ¬P.onBit j u) : P.slice Q κ u = P.slice Q ι u := by
    simp only [slice,P.row_off g m,P.row_off h m]
  obtain ⟨fwd,rev⟩ := P.slice_travel (Q := Q) bad go (P.row_root o h) ab bd da
  rw [eq ma,eq mb,eq md] at rev
  obtain ⟨left,right⟩ := P.slice_route Q ι ab bd da
  have full (u : V) : (P.slice Q ι u).now.good ∧ (P.slice Q ι u).mid.good :=
    ⟨(P.part_sub ι _).1,Q.frame_good _⟩
  have z := ViewPair.flat_index (ViewPair.of_traverse (full a) (full b) (full d) left right fwd rev)
  rw [spin,P.chord_off Q ι ma mb,P.chord_off Q ι mb md,P.chord_off Q ι md ma]
  simpa only [sector,see,slice,P.row_off g ma,P.row_off g mb,P.row_off g md] using z

theorem Panel.stop_tag (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (ι : Bits G v x l c' → Bits G v x l c)
    (ma : P.nearBit j a) (mb : P.nearBit j b) (md : P.nearBit j d)
    (s : (P.slice Q ι a).stop (P.slice Q ι b) (P.slice Q ι d)) :
    P.sink Q j ι a b d := by
  have one {u w z : V} (h : P.nearBit j z)
      (m : (P.slice Q ι u).endsAt (P.slice Q ι w) (P.slice Q ι z)) :
      P.ended Q j ι u w z := by
    refine ⟨m,h.resolve_right ?_⟩
    exact fun t => (P.frame_good _).mp t.1 (.inl ((P.part_sub ι _).2.2.1 m.1.1))
  exact s.imp (one md) (Or.imp (one ma) (one mb))

theorem Panel.spin_law (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬ DoubleUse G v) (go : P.bothSteps Q ι κ id) (cutting : P.cutPair j ι κ)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    P.spin Q j ι a b d = 0 ∨
    P.spin Q j ι a b d = 1 ∧ P.sink Q j ι a b d ∨
    P.spin Q j ι a b d = -1 ∧ P.sink Q j ι b a d := by
  by_cases hit : P.onBit j a ∨ P.onBit j b ∨ P.onBit j d
  · have near : P.nearBit j a ∧ P.nearBit j b ∧ P.nearBit j d := by
      rcases hit with t|t|t
      · exact ⟨.inl t,P.adjacent_row cutting.1 t ab,P.adjacent_row cutting.1 t ((cut G v).symm da)⟩
      · exact ⟨P.adjacent_row cutting.1 t ((cut G v).symm ab),.inl t,P.adjacent_row cutting.1 t bd⟩
      · exact ⟨P.adjacent_row cutting.1 t da,P.adjacent_row cutting.1 t ((cut G v).symm bd),.inl t⟩
    obtain ⟨ma,mb,md⟩ := near
    obtain ⟨ga,_,ra⟩ := P.near_shape Q cutting ma
    obtain ⟨gb,_,rb⟩ := P.near_shape Q cutting mb
    obtain ⟨gd,_,rd⟩ := P.near_shape Q cutting md
    obtain ⟨left,right⟩ := P.slice_route Q ι ab bd da
    obtain ⟨_,_,_,_,h⟩ := cutting.2
    obtain ⟨fwd,rev⟩ := P.slice_travel (Q := Q) bad go (P.row_root cutting.1 h) ab bd da
    rw [← ra,← rb,← rd] at rev
    have t : (P.slice Q ι a).patch (P.slice Q ι b) (P.slice Q ι d) :=
      ⟨ga,gb,gd,left,right,fwd,rev⟩
    have eq : P.spin Q j ι a b d = (P.slice Q ι a).curl (P.slice Q ι b) (P.slice Q ι d) := by
      rw [spin,ViewPair.curl,P.chord_near Q cutting ma mb,P.chord_near Q cutting mb md,
        P.chord_near Q cutting md ma]
    rw [eq]
    exact (ViewPair.patch_curl t).imp_right
      (Or.imp (And.imp_right (P.stop_tag Q ι ma mb md)) (And.imp_right (P.stop_tag Q ι mb ma md)))
  simp only [not_or] at hit
  exact .inl (P.spin_far Q bad go cutting ab bd da hit.1 hit.2.1 hit.2.2)

end Xinghan.Joint
