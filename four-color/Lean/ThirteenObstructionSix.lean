import ThirteenObstructionFive

/-! 三对三子图只取两岸之间的边，删掉同岸可能存在的额外边后应用无三角形的上界。 -/

namespace Xinghan.Joint.Obstruction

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

variable {r : List V}

def across (G : Graph V) (l r : List V) : Graph V where
  edge i j := G.edge i j ∧ ((i ∈ l ∧ j ∈ r) ∨ (i ∈ r ∧ j ∈ l))
  symm e := ⟨G.symm e.1,e.2.elim (fun a => .inr a.symm) (fun a => .inl a.symm)⟩
  irr _ e := G.irr _ e.1

theorem no_triangle (G : Graph V) (d : ∀ i, i ∈ l → i ∉ r) : triangle_free (across G l r) := by
  intro i j k u v w
  have a := d i
  have b := d j
  have c := d k
  have x : (i ∈ l ∧ j ∈ r) ∨ (i ∈ r ∧ j ∈ l) := u.2
  have y : (i ∈ l ∧ k ∈ r) ∨ (i ∈ r ∧ k ∈ l) := v.2
  have z : (j ∈ l ∧ k ∈ r) ∨ (j ∈ r ∧ k ∈ l) := w.2
  grind only

theorem no_six (u : Supports G s) (p : atlas G fs) : ¬ K33 G := by
  rintro ⟨l,r,k,t,m,n,all⟩
  let H := across G l r
  obtain ⟨ts,h⟩ := inherited (H := H) u p (fun _ _ v => v.1)
  have d : ∀ i, i ∈ l → i ∉ r := fun i a b => G.irr _ (all _ _ a b)
  have v : Supports H (l ++ r) := by
    refine ⟨List.nodup_append.mpr ⟨m,n,?_⟩,?_⟩
    · rintro i a j b rfl
      exact d i a b
    intro a b e
    rcases e.2 with e|e
    · exact ⟨List.mem_append_left _ e.1,List.mem_append_right _ e.2⟩
    exact ⟨List.mem_append_right _ e.1,List.mem_append_left _ e.2⟩
  have cover (i) (a : i ∈ l ++ r) : 3 ≤ (neighbors H.edge (l ++ r) i).length := by
    rcases List.mem_append.mp a with b|b
    · rw [←t]
      exact n.length_le_of_subset (fun {j} c =>
        mem_neighbors.mpr ⟨List.mem_append_right _ c,all i j b c,.inl ⟨b,c⟩⟩)
    rw [←k]
    exact m.length_le_of_subset (fun {j} c =>
      mem_neighbors.mpr ⟨List.mem_append_left _ c,G.symm (all j i c b),.inr ⟨b,c⟩⟩)
  have eq : (l ++ r).length = 6 := by rw [List.length_append,k,t]
  have b : 3 * (l ++ r).length ≤ degreeSum H.edge (l ++ r) := Euler.sum_lower _ _ _ cover
  have c := (edge_bounds v h (by omega)).2 (no_triangle _ d)
  omega

end Xinghan.Joint.Obstruction
