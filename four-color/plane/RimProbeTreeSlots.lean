import RimProbeTreeExact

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

variable {E : V → V → Prop} {F : V → Prop} {A D : Finset V}
variable {P : V × V → Prop}


lemma nearby_ten (n : ℕ) (t : Time) :
    (∃ i : Fin 5, loopTick (n+(2*i.val+3)) = t) ∨
    (∃ i : Fin 5, loopTick (n+(2*i.val+3)+1) = t) := by
  let d := (t.val+10-((n+3)%10))%10
  let i : Fin 5 := ⟨d/2,by unfold d; omega⟩
  by_cases h : d % 2 = 0
  · left
    refine ⟨i,Fin.ext ?_⟩
    simp only [loopTick,i,d] at *
    omega
  right
  refine ⟨i,Fin.ext ?_⟩
  simp only [loopTick,i,d] at *
  omega

variable [Fintype V]

lemma FullFan.pass_slots

    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (r : rotorAt (fromTick B n) a) (u : a ≠ x) :
    (∑ i : Fin 5, (passingArcs R x S B (n+(2*i.val+3))).card) =
    directedAcross R x S B := by
  let l (i : Fin 5) := loopTick (n+(2*i.val+3))
  let g (t : Time) := (passingArcs R x S B t.val).card
  have w := h.twenty z k d b
  rw [←passingArcs.total]
  calc
    _ = ∑ i, g (l i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg Finset.card (passingArcs.normal w _).symm
    _ = ∑ j ∈ Finset.univ.image l, g j := (Finset.sum_image (odd_pass_slots n).injOn).symm
    _ = ∑ t, g t := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ m
      rcases nearby_ten n t with ⟨i,f⟩|⟨i,f⟩
      · exact (m (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,f⟩)).elim
      have e := (h.rests_alternate z k d b c _).mpr (r.no_pause u i)
      unfold g
      rw [←f,passingArcs.normal w,passingArcs.empty_of_rest b.mark_run e,Finset.card_empty]
end Frontier

end Xinghan.Plane
