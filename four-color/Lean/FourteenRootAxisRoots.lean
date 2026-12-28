import FourteenRootAxisSelection

/-! 只选从第三席出发的 AC 根分量和从第二席出发的 BD 根分量。两个分量不必给出具体路径表。 -/

namespace Xinghan.Joint.RootAxis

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
variable {p q : V → Int}

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}
open Xinghan.Joint.RimSignal
variable {r t : Int}
open Xinghan.Joint.Winding
open Xinghan.Joint.TripleField
open Xinghan.Joint.Clusters (part)
variable {A B C : V → V → V → Prop} {θ : V → V → V → Int}
open Xinghan.Joint.Pieces
variable {e f : Edge V}
open Xinghan.Joint.Axis
variable {i j i₁ i₂ i₃ i₄ : Seat} {α β : Int} {J K : V → V → Int}
open Xinghan.Joint.CutPath
open Xinghan.Joint.HiddenAxis
open Xinghan.Joint.Hinge (diamond)
open Xinghan.Joint.Completion (tones)
open Xinghan.Kempe (Link Two)
variable {L M N : V → Prop}

def ac (G : Graph V) (v : V) (Y : Seat → V) (g : V → Color) :=
  Link (cut G v).edge g (tones .A) (tones .C) (Y .r)
def bd (G : Graph V) (v : V) (Y : Seat → V) (g : V → Color) :=
  Link (cut G v).edge g (tones .B) (tones .D) (Y .q)
def roots (G : Graph V) (v : V) (Y : Seat → V) (g : V → Color) :=
  fun i => ac G v Y g i ∨ bd G v Y g i

theorem link_closed {c d : Color} (r : c ≠ d) (t : direction c d = 2)
    (u : Proper G.edge g) (e : G.edge x y) (h : observed g x y = 2)
    (k : Link G.edge g c d z x) : Link G.edge g c d z y := by
  apply k.step (.inl e)
  rcases k.ends with a|a
  · right
    apply dir_injective (u _ _ e) (a.symm ▸ r)
    unfold observed at h
    rw [h,a,t]
  left
  apply dir_injective (u _ _ e) (a.symm ▸ r.symm)
  unfold observed at h
  rw [h,a,dir_symm,t]

theorem root_stable (p : Panel G v Y l tones g) :
    stable_set (cut G v) (observed g) (roots G v Y g) := by
  have t {x y : V} (e : (cut G v).edge x y) (h : observed g x y = 2)
      (k : roots G v Y g x) : roots G v Y g y := by
    rcases k with k|k
    · left
      exact link_closed (c := tones .A) (d := tones .C) (by simp [tones]) rfl p.proper e h k
    right
    exact link_closed (c := tones .B) (d := tones .D) (by simp [tones]) rfl p.proper e h k
  intro i j e h
  exact ⟨t e h,t ((cut G v).symm e) (by unfold observed; rw [dir_symm]; exact h)⟩

theorem rim_colors (p : Panel G v Y l tones g) :
    g (Y .p) = tones .A ∧ g (Y .q) = tones .B ∧ g (Y .r) = tones .A ∧
    g (Y .s) = tones .C ∧ g (Y .t) = tones .D :=
  ⟨p.chart.read .p,p.chart.read .q,p.chart.read .r,p.chart.read .s,p.chart.read .t⟩

theorem four_inside (p : Panel G v Y l tones g) (bad : ¬DoubleUse G v) :
    ¬roots G v Y g (Y .p) ∧ roots G v Y g (Y .q) ∧ roots G v Y g (Y .r) ∧
    roots G v Y g (Y .s) ∧ roots G v Y g (Y .t) := by
  obtain ⟨a,b,c,d,e⟩ := rim_colors p
  have r : ac G v Y g (Y .r) := .start (.inl c)
  have t : bd G v Y g (Y .q) := .start (.inl b)
  have w := p.wheel
  refine ⟨?_,.inr t,.inl r,.inl (.step r (.inl (w.edge .r)) (.inr d)),.inr ?_⟩
  · intro h
    rcases h with l|l
    · apply bad
      exact Fixed.collision_wins w p.proper p.chart
        ((reverse_walk l).step (.inl (w.edge .r)) (.inr d))
    have f := l.ends
    simp [Two,a,tones] at f
  have n : ¬Colorable G.edge := fun h => bad ((double_iff w.rim rfl).mpr h)
  have u := (colorable_or_hub w.planar w.rim (w.ring .p) (w.ring .q) (w.ring .r)
    (w.ring .s) (w.ring .t) p.proper (a.trans c.symm)).resolve_left n
  have h := u.2.2.1
  rw [b,e] at h
  exact h

end Xinghan.Joint.RootAxis
