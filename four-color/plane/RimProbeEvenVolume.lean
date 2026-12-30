import RimProbeEvenExact

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

def vTwo (c : Hue) : ℤ := if c = q2 then 1 else 0

def volTwo (R : V → V → Prop) (S : Finset V) (f : V → Hue) : ℤ :=
  ∑ v ∈ S, ((friends R S v).card - (2:ℤ)) * vTwo (f v)

lemma turn_neighbours (z : Neighbours R) (S : Finset V) (F : V → ℤ) :
    (∑ i ∈ S, ∑ j ∈ friends R S i, F j) =
    ∑ i ∈ S, ((friends R S i).card : ℤ) * F i := by
  simp only [friends,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [←nsmul_eq_mul,←Finset.sum_const,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  exact if_congr ⟨z.back _ _,z.back _ _⟩ rfl rfl

lemma three_sides : ∀ u : Hue,
    sideTax q0 q2 u + sideTax q1 q2 u + sideTax q2 q3 u = 2 + 4 * vTwo u := by decide

lemma three_links : ∀ u v : Hue, u ≠ v →
    edgeTax q0 q2 u v + edgeTax q1 q2 u v + edgeTax q2 q3 u v = vTwo u + vTwo v := by decide

theorem volTwo.count (z : Neighbours R) (S : Finset V) (f : V → Hue)
    (u : ∀ i ∈ S, ∀ j ∈ S, R i j → f i ≠ f j) :
    pairCost R S f q0 q2 + pairCost R S f q1 q2 + pairCost R S f q2 q3 =
    2 * ((S.card : ℤ) - volTwo R S f) := by
  have m : (∑ i ∈ S, ∑ j ∈ friends R S i,
      (edgeTax q0 q2 (f i) (f j) + edgeTax q1 q2 (f i) (f j) + edgeTax q2 q3 (f i) (f j))) =
      ∑ i ∈ S, ∑ j ∈ friends R S i, (vTwo (f i) + vTwo (f j)) := by
    apply Finset.sum_congr rfl
    intro i a
    apply Finset.sum_congr rfl
    intro j b
    obtain ⟨e,r⟩ := friend_mem.mp b
    exact three_links _ _ (u i a j e r)
  simp only [pairCost,tax_sites,tax_links,sub_add_sub_comm,←Finset.sum_add_distrib,
    three_sides,m]
  have w := turn_neighbours z S (fun i => vTwo (f i))
  simp only [volTwo,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,w,sub_mul,
    Finset.sum_sub_distrib,←Finset.mul_sum]
  ring
end Frontier

end Xinghan.Plane
