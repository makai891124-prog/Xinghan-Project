import MixCount

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I J : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U : Set (Site G)} {u w : D → ℚ} {h : G.PlainCubic}
variable {M : D → Bool} {r s t : D → Pairing.Bit}

open Pairing


def net (h : G.PlainCubic) : Network D (Site G) where
  src := site G
  rev := G.edge
  undo := G.plain_eq h.plain

lemma local_mass (h : G.PlainCubic) (u : D → ℚ) (x : D) :
    Marginal.mass (net h) u (site G x) =
      u x + u (G.node x) + u (G.node (G.node x)) := by
  have h1 := (G.cubicP.mp h.cubic x (Set.mem_univ _)).2
  have h2 : x ≠ G.node (G.node x) := by
    intro e
    have eq := congrArg G.node e
    rw [G.cubic_eq h.cubic] at eq
    exact h1 eq
  have hn : G.node x ≠ G.node (G.node x) := fun e => h1.symm (G.nodeI e)
  have hh : x ∉ ({G.node x,G.node (G.node x)} : Finset D) := by simp [h1.symm,h2]
  have eq : Marginal.mass (net h) u (site G x) =
      ∑ y ∈ Finset.univ.filter (fun y => site G y = site G x), u y := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases d : site G y = site G x
    · rw [ite_eq_left (show (net h).src y = site G x from d),ite_eq_left d]
    rw [ite_eq_right (show (net h).src y ≠ site G x from d),ite_eq_right d]
  rw [eq,cubic_flags h.cubic,Finset.sum_insert hh,Finset.sum_pair hn,←add_assoc]

lemma three_edges (h : G.PlainCubic) (hp : G.PlanarBridgeless)
    (o : Odd U.ncard) : 3 ≤ borderSize G U := by
  obtain ⟨k,t⟩ := start_five hp h.plain
  exact three_out h (flow_gradient h t) o

lemma no_loop (h : G.PlainCubic) (hp : G.PlanarBridgeless) (x : D) :
    site G x ≠ site G (G.edge x) := by
  intro e
  let S : Set (Site G) := {site G x}
  have k := three_edges h hp (U:=S) (by simp [S])
  have a := total_mass h.cubic S
  have b : borderSize G S < Pairing.mass G S := by
    apply Finset.sum_lt_sum
    · intro y _
      by_cases t : site G y ∈ S
      · rw [ite_eq_left t]
        split <;> omega
      rw [ite_eq_right (show ¬exiting G S y from fun r => t r.1),ite_eq_right t]
    refine ⟨x,Finset.mem_univ _,?_⟩
    have f : site G x ∈ S := Set.mem_singleton _
    rw [ite_eq_right (show ¬exiting G S x from fun r => r.2 (e ▸ f)),ite_eq_left f]
    exact Nat.zero_lt_one
  rw [a] at b
  simp [S] at b
  exact not_lt.mpr k b

end Marginal

end Xinghan.Plane
