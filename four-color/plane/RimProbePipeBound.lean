import RimProbePipeOptimal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

theorem stream_minimax (h : G.PlainCubic) (b : Site G → ℤ) :
    ∃ f U, UnitStream G f ∧ missedDemand G b f = cutDefect G b U ∧
      (∀ g, UnitStream G g → missedDemand G b f ≤ missedDemand G b g) ∧
      ∀ W, cutDefect G b W ≤ cutDefect G b U := by
  obtain ⟨f,p⟩ := bestDemand.exists_best G b
  obtain ⟨U,q⟩ := p.upper_cut h
  exact ⟨f,U,p.1,q,p.2,fun W => (p.1.lower_cut h b W).trans q.le⟩

lemma wholeLoad.univ (b : Site G → ℤ) :
    wholeLoad b Finset.univ = ∑ i, b i := by simp [wholeLoad]

lemma UnitStream.total (h : G.PlainCubic) (p : UnitStream G f) :
    (∑ i, divergence G f i) = 0 := by
  have q := cut_formula h f p.anti (fun _ => True)
  simpa [exiting] using q

lemma missedDemand.zero (h : G.PlainCubic) (p : UnitStream G f)
    (t : (∑ i, b i) = 0) :
    missedDemand G b f = 0 ↔ ∀ i, divergence G f i = b i := by
  constructor
  · intro a
    have k (i : Site G) : 0 ≤ divergence G f i - b i := by
      have q := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => le_max_right _ _)).mp
        (show (∑ i, max (b i - divergence G f i) 0) = 0 from a) i (Finset.mem_univ _)
      omega
    have d : (∑ i, (divergence G f i - b i)) = 0 := by
      rw [Finset.sum_sub_distrib,p.total h,t,sub_self]
    exact fun i => sub_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => k i)).mp d i (Finset.mem_univ _))
  intro a
  simp [missedDemand,a]

end Frontier

end Xinghan.Plane
