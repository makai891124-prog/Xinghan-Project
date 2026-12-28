import FourteenRootStripPath

/-! 任取一条允许的路径，即使它回头或重复经过同一面，也不能漏掉任何一条跨根实边。 -/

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

theorem restricted_const {a b : Color} (e : direction a b = 2)
    (h : Proper (cut G v).edge g)
    (u : ∀ x y, (cut G v).edge x y → F x y → at_root G v Y g x y ≠ 2)
    (t : CutPath.step (cut G v) F Y .q .s p)
    (r : Link (cut G v).edge g a b x y) : p x = p y := by
  induction r with
  | start => rfl
  | @step i j l n f ih =>
    have b : (cut G v).edge i j := n.elim id (fun k => (cut G v).symm k)
    have k := axis_two e h b l.ends f
    apply ih.trans
    refine t.off _ _ b (fun v => u _ _ b v ?_)
    unfold at_root panel
    rw [k]
    split <;> rfl

theorem must_use (m : Completion.scene G s v Y fs) (a : Panel G v Y l tones g)
    (d : undirected (cut G v) F)
    (u : ∀ x y, (cut G v).edge x y → F x y → at_root G v Y g x y ≠ 2)
    (r : passes fs F (Axis.edge Y .q) (Axis.edge Y .s))
    (e : (cut G v).edge x y) (h : bridge G v Y g x y) : F x y := by
  obtain ⟨p,t⟩ := integrate m d r
  have i := t.ends .q
  change p (Y .r) - p (Y .q) = 1 at i
  have f (x) (l : ac G v Y g x) : p (Y .r) = p x :=
    restricted_const (a := tones .A) (b := tones .C) rfl a.proper u t l
  have k (x) (l : bd G v Y g x) : p (Y .q) = p x :=
    restricted_const (a := tones .B) (b := tones .D) rfl a.proper u t l
  apply Classical.byContradiction
  intro n
  have j := t.off _ _ e n
  rcases h with ⟨b,c⟩|⟨b,c⟩
  · rw [f _ b,k _ c] at i
    omega
  rw [k _ b,f _ c] at i
  omega

theorem exact_range (m : Completion.scene G s v Y fs) (a : Panel G v Y l tones g)
    (d : undirected (cut G v) F)
    (u : ∀ x y, (cut G v).edge x y → F x y → at_root G v Y g x y ≠ 2)
    (r : passes fs F (Axis.edge Y .q) (Axis.edge Y .s))
    (e : (cut G v).edge x y) : F x y ↔ bridge G v Y g x y :=
  ⟨fun t => crossing a e (u _ _ e t),must_use m a d u r e⟩

end Xinghan.Joint.RootStrip
