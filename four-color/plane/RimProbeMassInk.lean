import RimProbeMassMinor

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

variable [Fintype V]

def shadeLoad (R : V → V → Prop) (S : Finset V) (x : V) (f : V → Hue) (d : Hue) : ℤ :=
  ∑ v : V, if v ≠ x ∧ f v = d then ((friends R S v).card : ℤ) else 0

lemma shadeLoad.eq (R : V → V → Prop) (S : Finset V) (t : fixedHue x f g d) :
    shadeLoad R S x f d = shadeLoad R S x g d := by
  apply Finset.sum_congr rfl
  intro v _
  by_cases e : v = x
  · simp [e]
  simp [e,t _ e]

lemma shadeLoad.go (R : V → V → Prop) (S : Finset V) (t : pulse f g x) :
    shadeLoad R S x f q3 = shadeLoad R S x g q2 := by
  apply Finset.sum_congr rfl
  intro v _
  by_cases e : v = x
  · simp [e]
  simp [e,(t _ e).2]

lemma sum_one_site (R : V → V → Prop) (S : Finset V) (x : V) :
    ((friends R S x).card : ℤ) =
    ∑ v : V, if v = x then ((friends R S v).card : ℤ) else 0 := by
  simp

lemma rimMinor.mass (R : V → V → Prop) (S : Finset V) (f : V → Hue)
    (x : V) (u : d ≠ q2) :
    vertexMass R S (rimMinor x f d) = ((friends R S x).card : ℤ) +
      shadeLoad R S x f q2 + shadeLoad R S x f d := by
  unfold vertexMass shadeLoad
  rw [sum_one_site,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases e : v = x
  · simp [bitMass,rimMinor,e]
  by_cases t : f v = d
  · simp [e,t,u,rimMinor,bitMass]
  by_cases m : f v = q2
  · simp [e,m,u.symm,rimMinor,bitMass]
  simp [e,t,m,rimMinor,bitMass]

lemma all_load (R : V → V → Prop) (S : Finset V) (f : V → Hue) (x : V) :
    vertexMass R S (fun _ => true) = ((friends R S x).card : ℤ) +
      shadeLoad R S x f q0 + shadeLoad R S x f q1 +
      shadeLoad R S x f q2 + shadeLoad R S x f q3 := by
  unfold vertexMass shadeLoad
  rw [sum_one_site,←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases e : v = x
  · simp [bitMass,e]
  rcases (by decide : ∀ u : Hue, u = q0 ∨ u = q1 ∨ u = q2 ∨ u = q3) (f v) with r|r|r|r <;>
    simp [r,e,bitMass,q0,q1,q2,q3]
end Frontier

end Xinghan.Plane
