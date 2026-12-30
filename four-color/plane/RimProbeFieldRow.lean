import RimProbeFieldTen

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {m : V → ℕ}

variable {b : Hue ≃ K} {a : K}


variable [Fintype V] {p : Fin 5 → V}

variable {L J : List (V × V)} {d : ℕ}

def fullRow (L : List (V × V)) (m : V → ℕ) : Prop :=
  ∃ j : ℕ, L.length + (∑ v, m v) = 3 * Fintype.card V + 3 * j

theorem tripleHit.total (t : ∀ v, tripleHit (m v)) : fullRow [] m := by
  refine ⟨∑ v, (m v / 3 - 1),?_⟩
  have h : 3 * Fintype.card V = ∑ _v : V, 3 := by simp [mul_comm]
  rw [h,Finset.mul_sum,←Finset.sum_add_distrib,List.length_nil,zero_add]
  apply Finset.sum_congr rfl
  intro v _
  have w := t v
  unfold tripleHit at w
  omega

theorem tipCount.budget (u : tipCount L m ≠ 0) : fullRow L m := by
  induction L generalizing m with
  | nil =>
    rw [tipCount] at u
    split at u
    · exact tripleHit.total (by assumption)
    contradiction
  | cons a t ih =>
    rw [tipCount] at u
    have b : ∃ v, tipCount t (moreDots m v) ≠ 0 := by
      by_contra! g
      rw [g,g,zero_add] at u
      contradiction
    obtain ⟨v,e⟩ := b
    obtain ⟨j,w⟩ := ih e
    rw [moreDots.count] at w
    refine ⟨j,?_⟩
    rw [List.length_cons]
    omega
end Frontier

end Xinghan.Plane
