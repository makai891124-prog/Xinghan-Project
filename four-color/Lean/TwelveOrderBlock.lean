import TwelveOrder

/-!
# 沿所有 BD 路统一出现的两个区段

必经点的次序取自删点后的可达性。同一对相邻必经点之间不能再有
别的必经点。由此两段各自可反向，整段前后可交换，但不能交错。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut reverse_walk)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Shadow.Seat
open Xinghan.Kempe (Color Walk Two Link)
open Xinghan.BitFiber
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e u z w y g h : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

/-- 只约束必经点之间的顺序，允许实际路径穿过其它非必经点。 -/
def Setup.cutNext (P : Setup G v x l f c) (σ : Bits G v x l c) (y z : V) :=
  P.cutBefore σ y z ∧
  ∀ w, P.halfCut σ w → P.cutBefore σ y w → ¬ P.cutBefore σ w z

theorem Setup.next_from_edge (P : Setup G v x l f c) (hs : P.live σ)
    (hy : P.halfCut σ y) (hz : P.halfCut σ z)
    (yz : (cut G v).edge y z) (h : P.cutBefore σ y z) :
    P.cutNext σ y z :=
  ⟨h,fun _ hw p q => P.cut_adjacent hs hy hw hz p q yz⟩

theorem Setup.cut_color (P : Setup G v x l f c) (hs : P.live σ)
    (hy : P.halfCut σ y) : Two (P.half σ) (f B) (f D) y :=
  hy _ (Fixed.stay_inside (P.middle_bd hs) (fun _ w => ⟨w.ends,w.ends⟩))

theorem Setup.cut_slide_left (P : Setup G v x l f c) (hs : P.live σ)
    (hb : P.halfCut σ b) (ab : (cut G v).edge a b) (by' : b ≠ y)
    (h : P.cutBefore σ a y) : P.cutBefore σ b y :=
  h.step (.inl ab) ⟨by',P.cut_color hs hb⟩

theorem Setup.cut_slide_right (P : Setup G v x l f c) (hs : P.live σ)
    (ha : P.halfCut σ a) (hy : P.halfCut σ y) (hz : P.halfCut σ z)
    (yz : (cut G v).edge y z) (az : a ≠ z) (h : P.cutBefore σ a y) :
    P.cutBefore σ a z :=
  (P.cut_compare hs ha hz az).resolve_right fun r =>
    P.cut_asymm hs ha hy h (P.cut_slide_left hs hy ((cut G v).symm yz) (Ne.symm h.ends.1) r)

structure Setup.cutBlocks (P : Setup G v x l f c) (σ : Bits G v x l c)
    (a b y z w : V) : Prop where
  pins : P.halfCut σ a ∧ P.halfCut σ b ∧
    P.halfCut σ y ∧ P.halfCut σ z ∧ P.halfCut σ w
  edges : (cut G v).edge a b ∧ (cut G v).edge y z ∧ (cut G v).edge z w
  pair : P.cutNext σ a b ∨ P.cutNext σ b a
  triple : (P.cutNext σ y z ∧ P.cutNext σ z w) ∨ (P.cutNext σ w z ∧ P.cutNext σ z y)
  separate :
    (∀ r, r = a ∨ r = b → ∀ s, s = y ∨ s = z ∨ s = w → P.cutBefore σ r s) ∨
    (∀ r, r = a ∨ r = b → ∀ s, s = y ∨ s = z ∨ s = w → P.cutBefore σ s r)
  middle : ∀ R : V → Prop,
    Walk (cut G v).edge (fun k => R k ∧ Two (P.half σ) (f B) (f D) k) y w → R z

theorem Setup.cut_blocks (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (e23 : P.innerStep fs σ i a b)
    (e78 : P.innerStep fs σ i y z) (e89 : P.innerStep fs σ i z w)
    (l2 : P.coilLevel σ a = 2) (l3 : P.coilLevel σ b = 3)
    (l7 : P.coilLevel σ y = 7) (l8 : P.coilLevel σ z = 8) (l9 : P.coilLevel σ w = 9) :
    P.cutBlocks σ a b y z w := by
  obtain ⟨ha,hb,_⟩ := P.forced_middle hs surface go e23 (.inl ⟨l2,l3⟩)
  obtain ⟨hz,hy,_⟩ := P.forced_middle hs surface go (P.step_back e78) (.inr ⟨l8,.inl l7⟩)
  obtain ⟨_,hw,_⟩ := P.forced_middle hs surface go e89 (.inr ⟨l8,.inr l9⟩)
  obtain ⟨_,_,_,_,ab,_⟩ := P.inner_triangle surface e23
  obtain ⟨_,_,_,_,yz,_⟩ := P.inner_triangle surface e78
  obtain ⟨_,_,_,_,zw,_⟩ := P.inner_triangle surface e89
  obtain ⟨order,bridge⟩ := P.cut_789 hs surface go e78 e89 l7 l8 l9
  refine ⟨⟨ha,hb,hy,hz,hw⟩,⟨ab,yz,zw⟩,?_,?_,?_,bridge⟩
  · exact (P.cut_compare hs ha hb (by rintro rfl; omega)).imp
      (P.next_from_edge hs ha hb ab) (P.next_from_edge hs hb ha ((cut G v).symm ab))
  · exact order.imp
      (fun o => ⟨P.next_from_edge hs hy hz yz o.1,P.next_from_edge hs hz hw zw o.2⟩)
      (fun o => ⟨P.next_from_edge hs hw hz ((cut G v).symm zw) o.1,
        P.next_from_edge hs hz hy ((cut G v).symm yz) o.2⟩)
  have early {r : V} (hr : P.halfCut σ r) (ry : r ≠ y) (rw : r ≠ w)
      (h : P.cutBefore σ r z) : ∀ s, s = y ∨ s = z ∨ s = w → P.cutBefore σ r s := by
    rintro s (rfl|rfl|rfl)
    · exact P.cut_slide_right hs hr hz hy ((cut G v).symm yz) ry h
    · exact h
    · exact P.cut_slide_right hs hr hz hw zw rw h
  have late {r : V} (yr : y ≠ r) (wr : w ≠ r)
      (h : P.cutBefore σ z r) : ∀ s, s = y ∨ s = z ∨ s = w → P.cutBefore σ s r := by
    rintro s (rfl|rfl|rfl)
    · exact P.cut_slide_left hs hy ((cut G v).symm yz) yr h
    · exact h
    · exact P.cut_slide_left hs hw zw wr h
  rcases P.cut_compare hs ha hz (by rintro rfl; omega) with h|h
  · left
    rintro r (rfl|rfl)
    · exact early ha (by rintro rfl; omega) (by rintro rfl; omega) h
    · exact early hb (by rintro rfl; omega) (by rintro rfl; omega)
        (P.cut_slide_left hs hb ab (by rintro rfl; omega) h)
  · right
    rintro r (rfl|rfl)
    · exact late (by rintro rfl; omega) (by rintro rfl; omega) h
    · exact late (by rintro rfl; omega) (by rintro rfl; omega)
        (P.cut_slide_right hs hz ha hb ab (by rintro rfl; omega) h)

end Xinghan.Joint
