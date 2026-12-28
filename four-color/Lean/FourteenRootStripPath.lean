import FourteenRootStripLevel

/-! 两个根区之间的全部跨边恰好等于同一个可达分量。每张接触面内只能沿唯一的另一条跨边继续。 -/

namespace Xinghan.Joint.RootStrip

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
open Xinghan.Joint.RootAxis
open Xinghan.Joint.Hinge (low high coupled two_levels)
open Xinghan.Joint.Area
variable {H₁ : V → V → Prop}

theorem two_cuts (m : Completion.scene G s v Y fs)
    (a : Panel G v Y l tones g) (bad : ¬DoubleUse G v) :
    ∃ p q, chart (cut G v) Y .t p q (low fs Y (at_root G v Y g) .t)
      (high fs Y (at_root G v Y g) .t) ∧ coupled (cut G v) (at_root G v Y g) p q := by
  obtain ⟨d,n,_,τ,h,t⟩ := root_data m a bad
  obtain ⟨r,_,i,j,k⟩ := n
  have b := all_linked m bad h t d (i := .q) (j := .s)
    (α := 0) (β := 1) rfl rfl (by omega) (.inl i) (.inl k)
  have c := all_linked m bad h t d (i := .t) (j := .r)
    (α := 2) (β := 1) rfl rfl (by omega) (.inl r) (.inl j)
  exact two_levels m d b c

theorem crossing (a : Panel G v Y l tones g)
    (e : (cut G v).edge x y) (d : at_root G v Y g x y ≠ 2) : bridge G v Y g x y := by
  unfold at_root panel at d
  split at d
  · rename_i r
    rcases r with ⟨r|r,t|t⟩
    · have u := axis_two (a := tones .A) (b := tones .C) rfl a.proper e r.ends t.ends
      rw [u] at d
      exact False.elim (d rfl)
    · exact .inl ⟨r,t⟩
    · exact .inr ⟨r,t⟩
    have u := axis_two (a := tones .B) (b := tones .D) rfl a.proper e r.ends t.ends
    rw [u] at d
    exact False.elim (d rfl)
  exact False.elim (d rfl)

theorem one_component (m : Completion.scene G s v Y fs)
    (a : Panel G v Y l tones g) (bad : ¬DoubleUse G v) (e : (cut G v).edge x y) :
    bridge G v Y g x y ↔ low fs Y (at_root G v Y g) .t x y := by
  constructor
  · intro k
    obtain ⟨p,q,b,c⟩ := two_cuts m a bad
    obtain ⟨u,t⟩ := levels a c b
    apply b.xstep _ _ e
    rcases k with ⟨h,j⟩|⟨h,j⟩
    · rw [u _ h,t _ j]
      omega
    rw [t _ h,u _ j]
    omega
  intro u
  have t : Axis.selected 0 1 (at_root G v Y g x y) := u.ends
  unfold Axis.selected at t
  exact crossing a e (by omega)

end Xinghan.Joint.RootStrip
