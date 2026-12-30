import RimProbeWheelLink

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}
variable {N m j : ℕ} {i : Fin 5}

variable {d : ℕ} [NeZero d] {u : Fin d → V}

theorem FullFan.link_two
    (h : FullFan R a u) (k : 3 ≤ d) (z : a ≠ x) (l : ∀ i, u i ≠ x)
    (q : quarterBeat B a N) (r : markRun R x B) (g : recursTwenty x B) (i : Fin d) :
    2 ≤ linkPrice B N u i ∧
    (linkPrice B N u i = 2 → echoCost B N (u i) (u (i+1)) = 0 ∧
      pitchCost B N (u i) + pitchCost B N (u (i+1)) = 2) :=
  q.two r ⟨z,l i,h.spoke _⟩ ⟨z,l (i+1),h.spoke _⟩
    ⟨l _,l _,h.next_any (by omega) _⟩ g

theorem FullFan.link_score
    (h : FullFan R a u) (k : 3 ≤ d) (z : a ≠ x) (l : ∀ i, u i ≠ x)
    (q : quarterBeat B a N) (r : markRun R x B) (g : recursTwenty x B) :
    2 * d ≤ 2 * pitchTotal B N u + echoTotal B N u ∧
    d ≤ pitchTotal B N u + echoTotal B N u := by
  have m : (∑ _i : Fin d, (2:ℕ)) ≤ ∑ i, linkPrice B N u i := by
    apply Finset.sum_le_sum
    exact fun i _ => (h.link_two k z l q r g i).1
  rw [linkPrice.sum] at m
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at m
  omega

theorem FullFan.link_tight
    (h : FullFan R a u) (k : 3 ≤ d) (z : a ≠ x) (l : ∀ i, u i ≠ x)
    (q : quarterBeat B a N) (r : markRun R x B) (g : recursTwenty x B) (m : pitchTotal B N u + echoTotal B N u ≤ d) :
    pitchTotal B N u = d ∧ echoTotal B N u = 0 ∧
    ∀ i, pitchCost B N (u i) + pitchCost B N (u (i+1)) = 2 := by
  have t := h.link_score k z l q r g
  refine ⟨by omega,by omega,?_⟩
  intro i
  have w := h.link_two k z l q r g i
  refine (w.2 ?_).2
  by_contra! e
  have b : (∑ _i : Fin d, (2:ℕ)) < ∑ i, linkPrice B N u i :=
    Finset.sum_lt_sum (fun j _ => (h.link_two k z l q r g j).1)
      ⟨i,Finset.mem_univ _,lt_of_le_of_ne w.1 e.symm⟩
  rw [linkPrice.sum] at b
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at b
  omega
end Frontier

end Xinghan.Plane
