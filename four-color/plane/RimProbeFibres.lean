import RimProbeFanArc

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}


lemma same_forward (z : ApexRim R x u) (e : a < b) (g : b < c) (h : c < d)
    (p : fourRuns a b c d i = fourRuns a b c d j) (q : i ≤ j) :
    connect (levelPath R (onRimMap u (fourRuns a b c d))) (u i) (u j) := by
  apply along_indices q
  intro k l w y r
  refine ⟨z.step r,?_⟩
  rw [onRim_eq z.inj,onRim_eq z.inj]
  exact congrArg u ((four_in p w (by omega) e g h).symm.trans
    (four_in p (by omega) y e g h))

variable [Fintype V]

theorem four_drawn (hr : Neighbours R) (p : Drawn R) (z : ApexRim R x u)
    (e : a < b) (g : b < c) (h : c < d) :
    Drawn (quotientAdj R (onRimMap u (fourRuns a b c d))) := by
  let r := fourRuns a b c d
  apply draw_fibres hr p
  · intro v
    by_cases t : ∃ i, u i = v
    · obtain ⟨i,rfl⟩ := t
      rw [onRim_eq z.inj]
      rcases le_total (r i) i with k|k
      · exact same_forward z e g h (four_idem e g h i) k
      · apply (symmetric_parts (A:=levelPath R (onRimMap u r))
          (fun _ _ d => ⟨hr.back _ _ d.1,d.2.symm⟩)).symm
        exact same_forward z e g h (four_idem e g h i).symm k
    rw [offRim_eq (fun i a => t ⟨i,a⟩)]
  intro v
  by_cases t : ∃ i, u i = v
  · obtain ⟨i,rfl⟩ := t
    rw [onRim_eq z.inj,onRim_eq z.inj,four_idem e g h]
  exact congrArg _ (offRim_eq (fun i a => t ⟨i,a⟩))

end Frontier

end Xinghan.Plane
