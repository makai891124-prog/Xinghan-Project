import MixPreserve

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}

variable {L : Network D V}
variable [Fintype D]


def between (L : Network D V) (w : D → ℚ) (S T : Set V) :=
  ∑ x, if L.src x ∈ S ∧ L.dst x ∈ T then w x else 0

lemma between_swap (p : UnitLoad L w) (S T : Set V) :
    between L w S T = between L w T S := by
  apply Fintype.sum_bijective L.rev L.undo.bijective
  intro x
  rw [p.symm,L.back]
  change _ = if L.dst x ∈ T ∧ L.src x ∈ S then _ else _
  simp only [and_comm]

lemma cut_union (p : UnitLoad L w) (d : Disjoint S T) :
    cut L w (S ∪ T) + 2 * between L w S T = cut L w S + cut L w T := by
  rw [two_mul]
  conv => lhs;rhs;rhs;rw [between_swap p S T]
  rw [cut,between,between,cut,cut,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases a : L.src x ∈ S
  · have b := Set.disjoint_left.mp d a
    by_cases c : L.dst x ∈ S
    · simp [Network.out,a,b,c,Set.disjoint_left.mp d c]
    by_cases f : L.dst x ∈ T <;> simp [Network.out,a,b,c,f]
  by_cases b : L.src x ∈ T
  · by_cases c : L.dst x ∈ T
    · simp [Network.out,a,b,c,Set.disjoint_left.mp d.symm c]
    by_cases f : L.dst x ∈ S <;> simp [Network.out,a,b,c,f]
  simp [Network.out,a,b]

lemma add_site (p : UnitLoad L w) (a : L.src x ∈ S) (b : L.dst x ∉ S) :
    cut L w (insert (L.dst x) S) + 2*w x ≤ cut L w S + 1 := by
  have k : w x ≤ between L w S {L.dst x} := by
    unfold between
    apply le_trans _ (Finset.single_le_sum (a:=x) _ (Finset.mem_univ _))
    · rw [ite_eq_left (And.intro a (Set.mem_singleton _))]
    intro i _
    split
    · exact p.nn i
    exact le_rfl
  have d : Disjoint S {L.dst x} := Set.disjoint_singleton_right.mpr b
  have e := cut_union p d
  rw [Set.union_singleton,cut_one p] at e
  linarith only [e,k]

end Marginal

end Xinghan.Plane
