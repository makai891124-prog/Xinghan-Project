import ThirteenCrossFive

/-! 每次把一个已接根顶点的相邻点加入支撑，至少消耗一条真实边。 -/

namespace Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

def rooted (G : Graph V) (A : V → Prop) (s u : List V) :=
  ∀ i ∈ s, A i → ∃ z ∈ u, Walk G.edge A z i

theorem path_first {r : List V} (p : Walk G.edge A x y) (m : x ∈ r) :
    y ∈ r ∨ ∃ i j, i ∈ r ∧ j ∉ r ∧ A j ∧ G.edge i j := by
  induction p with
  | start => exact .inl m
  | @step i j _ e k ih =>
    by_cases t : j ∈ r
    · exact .inl t
    rcases ih with a|w
    · exact .inr ⟨i,j,a,t,k,undirect e⟩
    exact .inr w

theorem grow_score {u r : List V} (sup : Supports G s) (all : rooted G A s u)
    (old : u ⊆ r) (nd : r.Nodup) (sub : r ⊆ piece s A) :
    degreeSum G.edge r + 2 * (piece s A).length ≤
      degreeSum G.edge (piece s A) + 2 * r.length := by
  suffices aux : ∀ n, (piece s A).length - r.length = n →
      degreeSum G.edge r + 2 * (piece s A).length ≤
        degreeSum G.edge (piece s A) + 2 * r.length from aux _ rfl
  intro n
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    intro eq
    by_cases q : piece s A ⊆ r
    · have p := (List.perm_ext_iff_of_nodup nd (support_piece sup A).1).mpr
        fun a => ⟨fun m => sub m,fun m => q m⟩
      rw [degreeSum_perm G p,p.length_eq]
      exact Nat.le_refl _
    have miss : ∃ j ∈ piece s A, j ∉ r := by
      apply Classical.byContradiction
      exact fun no => q (fun {j} m => Classical.byContradiction (fun t => no ⟨j,m,t⟩))
    obtain ⟨j,m,t⟩ := miss
    obtain ⟨mj,aj⟩ := mem_piece.mp m
    obtain ⟨b,mb,p⟩ := all j mj aj
    obtain ⟨x,y,mx,ny,ay,e⟩ := (path_first p (old mb)).resolve_left t
    have nd' := List.nodup_cons.mpr ⟨ny,nd⟩
    have sub' : y :: r ⊆ piece s A :=
      List.cons_subset.mpr ⟨mem_piece.mpr ⟨(sup.2 _ _ e).2,ay⟩,sub⟩
    have go := nd'.length_le_of_subset sub'
    have lt : (piece s A).length - (y :: r).length < n := by
      simp only [List.length_cons] at *
      omega
    have q' := ih _ lt (fun {_} m => List.mem_cons_of_mem _ (old m)) nd' sub' rfl
    have add : x ∈ neighbors G.edge r y := Euler.mem_neighbors.mpr ⟨mx,G.symm e⟩
    have pos := List.length_pos_of_mem add
    rw [degreeSum_cons,List.length_cons] at q'
    omega

theorem rooted_lower {u : List V} (sup : Supports G s) (all : rooted G A s u)
    (nd : u.Nodup) (sub : u ⊆ piece s A) :
    2 * (piece s A).length ≤ degreeSum (partGraph G A).edge s + 2 * u.length := by
  have a := grow_score sup all (List.Subset.refl u) nd sub
  have same : degreeSum (partGraph G A).edge s = degreeSum G.edge (piece s A) := by
    rw [←piece_degree (A := A) (J := partGraph G A) (fun _ _ e => e.2)]
    apply degreeSum_congr (G := partGraph G A)
    intro i j m n
    exact ⟨fun p => p.1,fun p => ⟨p,(mem_piece.mp m).2,(mem_piece.mp n).2⟩⟩
  omega

end Xinghan.Joint.Crossing
