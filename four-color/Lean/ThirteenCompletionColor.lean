import ThirteenCompletionTake

/-! 把已有四色按角色统一重命名。选定的第一位只区分 AD 和 BC。 -/

namespace Xinghan.Joint.Completion

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse Xinghan.Joint.Excursion
open Xinghan.Joint.FillRim (triangular)
variable {K M R : V → Prop} {m n : V}

open Xinghan.Joint.Meetings
open Xinghan.Joint.Crossing (skew)
open Xinghan.Flux (Integrates)
variable {rows : List (List (Edge V))}
open Xinghan.Joint.Cover
open Xinghan.Joint.FillRim (addEdge add_support)
variable {fs ts us : List (functional V)} {f g q : functional V} {I J : fieldOf V} {o : V}
open Xinghan.Joint.Insert
open Xinghan.Joint.Crossing (skip degree_drop)
open Xinghan.Euler (degreeSum neighbors mem_neighbors)
open Xinghan.Joint.Omit
variable {π : V → V}
open Xinghan.Joint.Transfer
open Xinghan.Joint.Rank (triangle_free edge_bounds)
open Xinghan.Joint.Obstruction
open Xinghan.Joint.FillRim (critical_resilient automatic_geometry)
open Xinghan.Boundary (Colorable Proper Color)
open Xinghan.Shadow (Ink Seat)
open Xinghan.Flux (Surface)

variable {Y : Seat → V} {ρ : Ink → Color} {α : V → Color}

def tones : Ink → Color
  | .A => (false,false)
  | .B => (true,false)
  | .C => (true,true)
  | .D => (false,true)

theorem separate : ∀ {i j : Ink}, tones i = tones j → i = j := by
  intro i j h
  cases i <;> cases j <;> simp [tones] at h ⊢

theorem rename_color (w : Fixed.Wheel G v Y) (u : Supports (cut G v) l)
    (p : Fixed.Good G v α) (k : Shadow.Chart (α ∘ Y) .p ρ) :
    ∃ c, Panel G v Y l tones c := by
  let c := fun i => tones (Fixed.readRole ρ (α i))
  refine ⟨c,w,u,?_,⟨fun {_ _} t => separate t,?_⟩,rfl⟩
  · intro i j e t
    have h := congrArg ρ (separate t)
    rw [Fixed.readRole_spec k,Fixed.readRole_spec k] at h
    exact p _ _ e h
  intro i
  apply congrArg tones
  apply k.separate
  exact (Fixed.readRole_spec k _).trans (k.read i)

theorem initial (h : Critical G s) (w : Fixed.Wheel G v Y) :
    ∃ c, Panel G v Y (s.erase v) tones c := by
  obtain ⟨c,p,q,_⟩ := h.hub_forced w.planar w.rim (w.ring .p) (w.ring .q)
    (w.ring .r) (w.ring .s) (w.ring .t)
  have b := h.no_double w.rim (by simp)
  exact rename_color w (cut_support h.supp) p (Fixed.chart_at (o := .p) w b p q)

end Xinghan.Joint.Completion
