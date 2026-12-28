import FourteenRootAxisSplit

/-! 选中区与其余各面可以各自积分。未选面在第一份上三边全取二，因此交会边两侧都在选中区。 -/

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

theorem selection (m : Completion.scene G s v Y fs) (a : Proper (cut G v).edge g)
    (h : stable_set (cut G v) (observed g) L) :
    layout (cut G v) fs (only L) (panel (observed g) L) ∧
    layout (cut G v) fs (rest (only L)) (other (observed g) L) ∧
    Hinge.pure fs (only L) (panel (observed g) L) := by
  have u : Clusters.consistent fs (only L) := by
    intro i j k _
    unfold only
    grind only
  have v₀ : Clusters.consistent fs (rest (only L)) :=
    fun i j k f => not_congr (u i j k f)
  have d (x y z : V) (f : CyclicFace fs x y z) : observed g x y ≠ observed g x z := by
    obtain ⟨b,c,d⟩ := tri_edges m.shortest.1.1 f
    exact (all_directions (a _ _ b) (a _ _ c) (a _ _ d)).1
  refine ⟨⟨?_,?_,u,?_⟩,⟨?_,?_,v₀,?_⟩,?_⟩
  · intro i j
    unfold panel
    split <;> omega
  · intro i j _
    unfold panel observed
    rw [dir_symm]
    grind only
  · intro i j k f
    by_cases n : only L i j k
    · have p : observed g i j % 3 = observed g i j := dir_range _ _
      have q : observed g i k % 3 = observed g i k := dir_range _ _
      have t := d _ _ _ f
      have u := n.1
      simp only [panel,u,n.2.1,n.2.2,and_self,↓reduceIte]
      exact ⟨fun _ => n,fun _ => by omega⟩
    rw [(off m a h f n).1,(off_two m a h f n).1]
    simp [n]
  · intro i j
    have r : observed g i j % 3 = observed g i j := dir_range _ _
    unfold other
    split <;> omega
  · intro i j _
    unfold other observed
    rw [dir_symm]
    grind only
  · intro i j k f
    unfold rest
    by_cases n : only L i j k
    · simp [other,n.1,n.2.1,n.2.2,n]
    rw [(off m a h f n).2,(off_two m a h f n).2]
    simp [d _ _ _ f,n]
  intro i j k f t
  apply Classical.byContradiction
  intro n
  have := (off m a h f n).1
  omega

end Xinghan.Joint.RootAxis
