import RimProbePipeGrow

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

theorem reachesFrom.full (h : G.PlainCubic) (p : UnitStream G f) (a : reachesFrom G f b U)
    (s : ∀ W, reachesFrom G f b W → W.card ≤ U.card)
    (v : sourceAt G e ∈ U) (t : targetAt G e ∉ U) : f e = 1 := by
  have d := p.le e
  by_contra w
  have c := s (insert (targetAt G e) U) (by
    intro j r
    rcases Finset.mem_insert.mp r with rfl|k
    · obtain ⟨i,x,y⟩ := a _ v
      exact ⟨i,x,y.grow h v t (by omega)⟩
    obtain ⟨i,x,y⟩ := a _ k
    exact ⟨i,x,y.widen (Finset.subset_insert _ _)⟩)
  rw [Finset.card_insert_of_notMem t] at c
  omega

def missedDemand (G : Hypermap D) (b : Site G → ℤ) (f : D → ℤ) : ℤ :=
  ∑ i, max (b i - divergence G f i) 0

lemma missedDemand.nonneg (G : Hypermap D) (b : Site G → ℤ) (f : D → ℤ) :
    0 ≤ missedDemand G b f :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)

end Frontier

end Xinghan.Plane
