import FourteenHingeResult

/-! 沿方向二的真实连通分量选点。只留下三角面三个顶点都被选中的那一批，另一批独立保留。 -/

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

def stable_set (G : Graph V) (U : V → V → Int) (L : V → Prop) :=
  ∀ x y, G.edge x y → U x y = 2 → (L x ↔ L y)

def only (L : V → Prop) (x y z : V) := L x ∧ L y ∧ L z

noncomputable def panel (U : V → V → Int) (L : V → Prop) (x y : V) :=
  if L x ∧ L y then (1 - U x y)%3 else 2

noncomputable def other (U : V → V → Int) (L : V → Prop) (x y : V) :=
  if L x ∧ L y then 2 else U x y

theorem edge_two (m : Completion.scene G s v Y fs) (a : Proper (cut G v).edge g)
    (h : stable_set (cut G v) (observed g) L) (t : CyclicFace fs x y z)
    (n : ¬only L x y z) (d : L x ∧ L y) : observed g x y = 2 := by
  obtain ⟨u,v₀,w⟩ := tri_edges m.shortest.1.1 t
  have r : ¬ L z := fun j => n ⟨d.1,d.2,j⟩
  have p : direction (g x) (g z) ≠ 2 := fun e => r ((h _ _ ((cut G v).symm w) e).mp d.1)
  have q : direction (g y) (g z) ≠ 2 := fun e => r ((h _ _ v₀ e).mp d.2)
  obtain ⟨i,j,k⟩ := all_directions (a _ _ u) (a _ _ v₀) (a _ _ w)
  have b := dir_range (g x) (g y)
  have c := dir_range (g x) (g z)
  have f := dir_range (g y) (g z)
  unfold observed
  omega

theorem off (m : Completion.scene G s v Y fs) (a : Proper (cut G v).edge g)
    (h : stable_set (cut G v) (observed g) L) (t : CyclicFace fs x y z)
    (n : ¬only L x y z) :
    panel (observed g) L x y = 2 ∧ other (observed g) L x y = observed g x y := by
  unfold panel other
  split
  · rename_i b
    rw [edge_two m a h t n b]
    exact ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

theorem off_two (m : Completion.scene G s v Y fs) (a : Proper (cut G v).edge g)
    (h : stable_set (cut G v) (observed g) L) (t : CyclicFace fs x y z)
    (n : ¬only L x y z) :
    panel (observed g) L x z = 2 ∧ other (observed g) L x z = observed g x z := by
  have u : ¬only L z x y := fun b => n ⟨b.2.1,b.2.2,b.1⟩
  have r := off m a h (rotate (rotate t)) u
  simp only [panel,observed,other] at *
  rw [dir_symm]
  grind only

end Xinghan.Joint.RootAxis
