import RimProbePipeReach

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}


def reachesFrom (G : Hypermap D) (f : D → ℤ) (b : Site G → ℤ)
    (U : Finset (Site G)) :=
  ∀ j ∈ U, ∃ i, divergence G f i < b i ∧ canSend G f U i j

theorem reachesFrom.maximal (G : Hypermap D) (f : D → ℤ) (b : Site G → ℤ) :
    ∃ U, reachesFrom G f b U ∧ ∀ W, reachesFrom G f b W → W.card ≤ U.card := by
  let T := Finset.univ.filter (reachesFrom G f b)
  have p : ∅ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [reachesFrom]⟩
  obtain ⟨U,a,r⟩ := Finset.exists_max_image T Finset.card ⟨_,p⟩
  exact ⟨U,(Finset.mem_filter.mp a).2,fun W v => r W (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩)⟩

omit [Fintype D] in
theorem reachesFrom.source (p : UnitStream G f) (a : reachesFrom G f b U)
    (s : ∀ W, reachesFrom G f b W → W.card ≤ U.card)
    (d : divergence G f i < b i) : i ∈ U := by
  by_contra k
  have h := s (insert i U) (by
    intro j v
    rcases Finset.mem_insert.mp v with rfl|w
    · exact ⟨_,d,canSend.stay p _ _⟩
    obtain ⟨u,l,m⟩ := a j w
    exact ⟨u,l,m.widen (Finset.subset_insert _ _)⟩)
  rw [Finset.card_insert_of_notMem k] at h
  omega

end Frontier

end Xinghan.Plane
