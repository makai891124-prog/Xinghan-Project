import FourteenStripFlowResult

/-! 从同一份标准着色读出两个根分量。闭合性只依赖相邻三角面。 -/

namespace Xinghan.Joint.RootCurrent

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
open Xinghan.Joint.Area (reversed negative)
open Xinghan.Joint.Directed (path)
variable {L M N : V → Prop} {p q : V → Int}
open Xinghan.Joint.StripFlow
open Xinghan.Joint.RootAxis
open Xinghan.Joint.Completion (tones)
open Xinghan.Kempe (Link Two)
variable {g : V → Color}

theorem separate (a : ac G v Y g x) (b : bd G v Y g y) : g x ≠ g y := by
  have h := a.ends
  have t := b.ends
  simp only [Two,tones] at h t
  grind only

theorem joined (a : StripFlow.cross (ac G v Y g) (bd G v Y g) x y) :
    roots G v Y g x ∧ roots G v Y g y := by
  rcases a with ⟨i,j⟩|⟨i,j⟩
  · exact ⟨.inl i,.inr j⟩
  exact ⟨.inr i,.inl j⟩

theorem different_axis (a : Panel G v Y l tones g)
    (e : (cut G v).edge x y) (t : StripFlow.cross (ac G v Y g) (bd G v Y g) x y) :
    observed g x y ≠ 2 := by
  intro h
  rcases t with ⟨r,s⟩|⟨r,s⟩
  · have i := link_closed (c := tones .A) (d := tones .C) (by simp [tones]) rfl a.proper e h r
    exact separate i s rfl
  have i := link_closed (c := tones .B) (d := tones .D) (by simp [tones]) rfl a.proper e h r
  exact separate s i rfl

theorem whole (g : V → Color) (i : V) :
    Two g (tones .A) (tones .C) i ∨ Two g (tones .B) (tones .D) i := by
  have t := Bool.eq_false_or_eq_true (g i).2
  have u := Bool.eq_false_or_eq_true (g i).1
  have k : ((g i).1,(g i).2) = g i := rfl
  unfold Two tones
  grind only

theorem regions (m : sheet G v Y fs) (g : V → Color) :
    banks fs (ac G v Y g) (bd G v Y g) := by
  refine ⟨fun _ h k => separate h k rfl,?_⟩
  intro x y z f t
  obtain ⟨_,i,j⟩ := tri_edges m.shortest.1.1 f
  have u := whole g z
  rcases t with ⟨l,r⟩|⟨l,r⟩
  · exact u.imp (fun h => l.step (.inr j) h) (fun h => r.step (.inl i) h)
  exact u.imp (fun h => r.step (.inl i) h) (fun h => l.step (.inr j) h)

theorem linked (a : Panel G v Y l tones g) (h : bd G v Y g (Y .t)) :
    ports Y (ac G v Y g) (bd G v Y g) := by
  obtain ⟨p,b,c,d,_⟩ := rim_colors a
  have r : ac G v Y g (Y .r) := .start (.inl c)
  refine ⟨⟨?_,?_⟩,.start (.inl b),r,.step r (.inl (a.wheel.edge .r)) (.inr d),h⟩
  · intro t
    let w := a.wheel
    have nd := w.rim.1
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
    obtain ⟨⟨_,pr,ps,_⟩,⟨_,qs,qt⟩,⟨_,rt⟩,_⟩ := nd
    have nc := five_noncrossing w.planar (w.spoke .p) (w.spoke .q) (w.spoke .r)
      (w.spoke .s) (w.spoke .t) (w.ring .p) (w.ring .q) (w.ring .r) (w.ring .s)
      (w.ring .t) pr ps qs qt rt
    apply nc
    refine ⟨_,_,(reverse_walk t).step (.inl (w.edge .r)) (.inr d),h,?_⟩
    simp only [Two,tones]
    grind only
  intro t
  have l := t.ends
  simp [Two,p,tones] at l

theorem locations (a : Panel G v Y l tones g) (bad : ¬DoubleUse G v) :
    ports Y (ac G v Y g) (bd G v Y g) := by
  apply linked a
  apply (four_inside a bad).2.2.2.2.resolve_left
  intro t
  have e := (rim_colors a).2.2.2.2
  have l := t.ends
  simp [Two,e,tones] at l

end Xinghan.Joint.RootCurrent
