import RimProbeCutLoss

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

def cutMaxOn (R : V → V → Prop) (S : Finset V) (x : V → Bool) :=
  maximalBits (arcPorts R S) (S.card - 2) (fun i => x i)

abbrev aroundPair (R : V → V → Prop) (S : Finset V) (a b : V) := friends R (friends R S a) b

lemma aroundPair.mem : c ∈ aroundPair R S a b ↔ (c ∈ S ∧ R a c) ∧ R b c := by
  simp only [aroundPair,friend_mem]

lemma aroundPair.two (z : MaximalNet R S) (e : R a b) :
    ∃ c d, c ≠ d ∧ aroundPair R S a b = {c,d} :=
  Finset.card_eq_two.mp (z.common e)

theorem cutMaxOn.opposite (z : CutSite R S a b) (e : R a b) (h : x a = x b)
    (p : cutMaxOn R S x) (l : c ∈ aroundPair R S a b) : x a ≠ x c := by
  have v := shadeTips.loss z e h
  have u : bitLoss (arcPorts R S) (S.card-2) (fun i => x i) = 0 := by
    unfold cutMaxOn maximalBits at p
    rw [bitLoss,p,Nat.sub_self]
  have q : shadeTips R S x a b = aroundPair R S a b :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (z.common.le.trans (by omega))
  exact (Finset.mem_filter.mp (show c ∈ shadeTips R S x a b by rwa [q])).2

lemma shadeTips.flat (e : R a b) (z : CutSite R S a b) (h : x a = x b)
    (t : ∀ c ∈ aroundPair R S a b, x a = x c) :
    2 ≤ bitLoss (arcPorts R S) (S.card-2) (fun i => x i) := by
  have g := shadeTips.loss z e h
  have y : shadeTips R S x a b = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i d
    have w := Finset.mem_filter.mp d
    exact w.2 (t i w.1)
  simpa [y] using g
end Frontier

end Xinghan.Plane
