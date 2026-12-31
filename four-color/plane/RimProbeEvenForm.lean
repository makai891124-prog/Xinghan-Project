import RimProbeEvenAll

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable {z : V → Bool} {e j : V × V}

variable [Fintype V]

def cleanCuts (E : Finset (V × V)) (t : ℕ) :=
  (shadeSet E t).filter (allEven E)

lemma cleanCuts.mem : x ∈ cleanCuts E t ↔ maximalBits E t x ∧ allEven E x := by
  rw [cleanCuts,Finset.mem_filter,shadeSet.mem]

omit [Fintype V] in
theorem arcPorts.clean (g : Neighbours R) (h : Drawn R) (s : CoversNames R S)
    (d : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S) (r : S → Bool) :
    r ∈ cleanCuts (arcPorts R S) (S.card-2) ↔
      ∃ w, edgeLegal (arcPorts R S) (shadeHue r w) := by
  obtain ⟨c,q⟩ := arcPorts.full_bound g h s d
  rw [cleanCuts.mem]
  refine ⟨fun a => (arcPorts.first_bit g h s d a.1).mp a.2,?_⟩
  rintro ⟨w,t⟩
  exact ⟨((c.triple q _ _).mp t).1,fixedRows.valid c q t⟩

omit [Fintype V] in
theorem arcPorts.total_rows (g : Neighbours R) (h : Drawn R) (s : CoversNames R S)
    (d : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S) :
    let E := arcPorts R S
    (legalPanel E).card = ∑ r ∈ cleanCuts E (S.card-2), 2 ^ gapParts E r := by
  let E := arcPorts R S
  let A := cleanCuts E (S.card-2)
  have j : Finset.univ.filter (fun r => r ∈ A) = A := by ext; simp
  change (legalPanel E).card = ∑ r ∈ A, 2 ^ gapParts E r
  rw [fieldVote.total,←j,Finset.sum_filter]
  refine Finset.sum_congr (by ext; simp only [Finset.mem_univ]) ?_
  intro r _
  rw [←rowSolutions.count]
  by_cases k : r ∈ A
  · obtain ⟨w,t⟩ := (arcPorts.clean g h s d r).mp k
    rw [ite_eq_left k]
    exact rowSolutions.power t
  rw [ite_eq_right k,Finset.card_eq_zero]
  exact Finset.eq_empty_iff_forall_notMem.mpr fun w b =>
    k ((arcPorts.clean g h s d r).mpr ⟨w,rowSolutions.mem.mp b⟩)

end Frontier

end Xinghan.Plane
