import FourteenPairMeterResult

/-! 第二位为零的 AB 簇，第二位为一的 CD 簇。按原图上的任意两个起点给这对簇定标。 -/

namespace Xinghan.Joint.FourRoots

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
open Xinghan.Joint.RootCurrent
open Xinghan.Joint.PairMeter (value)
variable {K : V → Prop}

def ab (G : Graph V) (v : V) (g : V → Color) (x : V) :=
  Link (cut G v).edge g (tones .A) (tones .B) x

def cd (G : Graph V) (v : V) (g : V → Color) (x : V) :=
  Link (cut G v).edge g (tones .C) (tones .D) x

theorem split (g : V → Color) (i : V) :
    Two g (tones .A) (tones .B) i ∨ Two g (tones .C) (tones .D) i := by
  have t : (g i).2 = false ∨ (g i).2 = true := (Bool.eq_false_or_eq_true _).symm
  have u : (g i).1 = false ∨ (g i).1 = true := (Bool.eq_false_or_eq_true _).symm
  have k : ((g i).1,(g i).2) = g i := rfl
  unfold Two tones
  grind only

theorem apart (u : ab G v g a x) (t : cd G v g d y) : g x ≠ g y := by
  have r := u.ends
  have k := t.ends
  simp only [Two,tones] at r k
  grind only

theorem cover (m : sheet G v Y fs) (a d : V) (g : V → Color) :
    banks fs (ab G v g a) (cd G v g d) := by
  refine ⟨fun _ h k => apart h k rfl,?_⟩
  intro x y z f b
  obtain ⟨_,i,j⟩ := tri_edges m.shortest.1.1 f
  have u := split g z
  rcases b with ⟨l,r⟩|⟨l,r⟩
  · exact u.imp (fun h => l.step (.inr j) h) (fun h => r.step (.inl i) h)
  exact u.imp (fun h => r.step (.inl i) h) (fun h => l.step (.inr j) h)

theorem anchor (h : Panel G v Y l tones g) :
    ab G v g (Y .q) (Y .q) ∧ ab G v g (Y .q) (Y .r) ∧
    cd G v g (Y .s) (Y .s) ∧ cd G v g (Y .s) (Y .t) := by
  obtain ⟨_,b,c,d,e⟩ := rim_colors h
  have r : ab G v g (Y .q) (Y .q) := .start (.inr b)
  have t : cd G v g (Y .s) (Y .s) := .start (.inl d)
  exact ⟨r,.step r (.inl (h.wheel.edge .q)) (.inl c),t,
    .step t (.inl (h.wheel.edge .s)) (.inr e)⟩

end Xinghan.Joint.FourRoots
