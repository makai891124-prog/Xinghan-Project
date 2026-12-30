import MixEnsemble

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}

variable {L : Network D V}
variable [Fintype D]


def support (p : UnitLoad L w) : SimpleGraph V where
  Adj i j := ∃ x, 0 < w x ∧ L.src x = i ∧ L.dst x = j
  symm := by
    constructor
    rintro _ _ ⟨x,r,rfl,rfl⟩
    exact ⟨L.rev x,by rw [p.symm]; exact r,rfl,L.back x⟩
  loopless := by
    constructor
    rintro _ ⟨x,r,a,b⟩
    exact (ne_of_gt r) (p.loop x (a.trans b.symm))

variable [Fintype V]

lemma bound_one (p : UnitLoad L w) (S : Set V) (x : D) :
    (∑ B : Pairing.OddPart (support p) S, if L.out (Pairing.members B) x then w x else 0)
      ≤ if L.dst x ∈ S then w x else 0 := by
  by_cases o : ∃ B : Pairing.OddPart (support p) S, L.out (Pairing.members B) x
  · obtain ⟨A,q⟩ := o
    rw [Finset.sum_eq_single_of_mem A (Finset.mem_univ _),ite_eq_left q]
    · by_cases y : L.dst x ∈ S
      · rw [ite_eq_left y]
      rw [ite_eq_right y]
      exact le_of_not_gt (fun r => q.2 (Pairing.adjacent_mem q.1 ⟨x,r,rfl,rfl⟩ y))
    intro C _ n
    exact ite_eq_right (fun d => n (Pairing.no_share d.1 q.1))
  simp only [not_exists.mp o,ite_false,Finset.sum_const_zero]
  split
  · exact p.nn x
  exact le_rfl

lemma inlet (p : UnitLoad L w) (S : Set V) :
    (∑ x, if L.dst x ∈ S then w x else 0) = S.ncard := by
  have e : (∑ x, if L.dst x ∈ S then w x else 0) = ∑ x, if L.src x ∈ S then w x else 0 := by
    apply Fintype.sum_bijective L.rev L.undo.bijective
    intro x
    rw [p.symm]
    rfl
  rw [e,← Finset.sum_fiberwise Finset.univ L.src (fun x => if L.src x ∈ S then w x else 0)]
  have t (j : V) : (∑ x ∈ Finset.univ.filter (fun x => L.src x = j),
      if L.src x ∈ S then w x else 0) = if j ∈ S then (1:ℚ) else 0 := by
    split
    next q =>
      rw [←p.vertex j,mass]
      conv => rhs; rw [← Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x c
      rw [(Finset.mem_filter.mp c).2,ite_eq_left q]
    next q =>
      apply Finset.sum_eq_zero
      intro x c
      rw [(Finset.mem_filter.mp c).2,ite_eq_right q]
  simp only [t,Finset.sum_boole]
  rw [← Set.fintypeCard_eq_ncard S,Fintype.card_subtype]

theorem find_match (p : Feasible L w) :
    ∃ N : (support p.toUnitLoad).Subgraph, N.IsPerfectMatching := by
  apply SimpleGraph.tutte.mpr
  intro S d
  let P := support p.toUnitLoad
  have a : (Fintype.card (Pairing.OddPart P S) : ℚ) ≤ S.ncard := by
    calc
      _ = ∑ _B : Pairing.OddPart P S, (1:ℚ) := by simp
      _ ≤ ∑ B : Pairing.OddPart P S, cut L w (Pairing.members B) :=
        Finset.sum_le_sum (fun i _ => p.lower _ (Pairing.members_odd i))
      _ ≤ ∑ x, if L.dst x ∈ S then w x else 0 := by
        unfold cut
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum (fun x _ => bound_one p.toUnitLoad S x)
      _ = _ := inlet p.toUnitLoad S
  have e : Fintype.card (Pairing.OddPart P S) = (Pairing.restNet P S).coe.oddComponents.ncard :=
    Set.fintypeCard_eq_ncard _
  rw [e] at a
  exact (not_le.mpr d) (by exact_mod_cast a)

end Marginal

end Xinghan.Plane
