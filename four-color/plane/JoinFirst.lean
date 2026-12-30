import JoinLift
import JoinTutte

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}

open Fin.CommRing
variable {f g u v a₁ b₁ : D → Bit} {x y : D}

variable [Fintype D]

variable {U : Set (Site G)}

variable {B : Finset D} {P : SimpleGraph (Site G)}


variable {h : G.Plain} {N : (steps h B).Subgraph}


lemma avoid_next (hc : G.Cubic) (t : N.IsPerfectMatching) {x : D}
    (p : accepted t x = true) :
    accepted t (G.node x) = false ∧ accepted t (G.node (G.node x)) = false := by
  have d := (G.cubicP.mp hc x (Set.mem_univ _)).2
  constructor
  · apply Bool.eq_false_iff.mpr
    exact fun q => d (at_most_one t q p (same_site G x))
  apply Bool.eq_false_iff.mpr
  intro q
  have a := at_most_one t q p ((same_site G _).trans (same_site G x))
  exact d ((congrArg G.node a).symm.trans (G.cubic_eq hc x))

theorem lift_match (hc : G.Cubic) (t : N.IsPerfectMatching) :
    Perfect G (accepted t) := by
  refine ⟨accept_both t,?_⟩
  intro x
  obtain ⟨y,e,p⟩ := at_least_one t (site G x)
  have m : y ∈ Finset.univ.filter (fun y => site G y = site G x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
  rw [cubic_flags hc] at m
  simp only [Finset.mem_insert,Finset.mem_singleton] at m
  obtain ⟨i,j⟩ := avoid_next hc t p
  rcases m with rfl|rfl|rfl
  · exact Or.inl ⟨p,i,j⟩
  · rw [G.cubic_eq hc] at j
    exact Or.inr (Or.inl ⟨j,p,i⟩)
  rw [G.cubic_eq hc] at i j
  exact Or.inr (Or.inr ⟨i,j,p⟩)

theorem avoid_two (h : G.PlainCubic) (hp : G.PlanarBridgeless) (b : B.card ≤ 2) :
    ∃ M, Perfect G M ∧ ∀ d ∈ B, M d = false := by
  obtain ⟨k,r⟩ := start_five hp h.plain
  obtain ⟨N,t⟩ := get_simple h (flow_gradient h r) b
  refine ⟨_,lift_match h.cubic t,?_⟩
  intro d p
  apply Bool.eq_false_iff.mpr
  exact fun q => (use_agreed t ((accepted_iff t d).mp q)).1.1 p

theorem first_match (h : G.PlainCubic) (hp : G.PlanarBridgeless) :
    ∃ M, Perfect G M := by
  obtain ⟨M,p,_⟩ := avoid_two (B := ∅) h hp (by simp)
  exact ⟨M,p⟩

theorem through_edge (h : G.PlainCubic) (hp : G.PlanarBridgeless) (x : D) :
    ∃ M, Perfect G M ∧ M x = true := by
  have b : ({G.node x,G.node (G.node x)} : Finset D).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨M,t,w⟩ := avoid_two h hp b
  have a := w (G.node x) (by simp)
  have c := w (G.node (G.node x)) (by simp)
  refine ⟨M,t,?_⟩
  rcases t.one x with u|v|v
  · exact u.1
  · exact False.elim (Bool.noConfusion (a.symm.trans v.2.1))
  · exact False.elim (Bool.noConfusion (c.symm.trans v.2.2))

end Pairing

end Xinghan.Plane
