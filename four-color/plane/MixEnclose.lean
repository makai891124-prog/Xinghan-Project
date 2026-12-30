import MixGrowth

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}

variable {L : Network D V}
variable [Fintype D]

variable [Fintype V]


def Shut (L : Network D V) (u v : D → ℚ) (S W : Set V) :=
  W ⊆ S ∧ ∀ x, L.src x ∈ W → L.dst x ∈ S → L.dst x ∉ W → u x = 0 ∧ v x = 0

theorem enclose (p : Integral L u) (q : Integral L v) (e : i ∈ S) :
    ∃ W : Set V, i ∈ W ∧ Shut L u v S W ∧ cut L u W + cut L v W ≤ 2 := by
  let ok (W : Set V) := i ∈ W ∧ W ⊆ S ∧ cut L u W + cut L v W ≤ 2
  let F := Finset.univ.filter ok
  have j : ({i} : Set V) ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Set.mem_singleton _,Set.singleton_subset_iff.mpr e,?_⟩
    rw [cut_one p.toUnitLoad,cut_one q.toUnitLoad]
    norm_num
  obtain ⟨W,t,max⟩ := Finset.exists_max_image F Set.ncard ⟨_,j⟩
  obtain ⟨h,w,b⟩ := (Finset.mem_filter.mp t).2
  refine ⟨W,h,⟨w,?_⟩,b⟩
  intro x a g d
  by_contra z
  have m : 1 ≤ u x + v x := by
    rcases p.binary x with l|l <;> rcases q.binary x with r|r
    · exact False.elim (z ⟨l,r⟩)
    all_goals norm_num [l,r]
  have k : insert (L.dst x) W ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Set.mem_insert_of_mem _ h,
      Set.insert_subset g w,?_⟩
    linarith only [b,m,add_site p.toUnitLoad a d,add_site q.toUnitLoad a d]
  have r := max _ k
  rw [Set.ncard_insert_of_notMem d] at r
  omega

omit [Fintype V] in
theorem Shut.other {W : Set V} (p : Integral L u) (q : Integral L v) (a : Shut L u v S W) :
    Shut L u v S (S \ W) := by
  refine ⟨Set.sdiff_subset,?_⟩
  intro x j k d
  have g : L.dst x ∈ W := by by_contra n;exact d ⟨k,n⟩
  have r := a.2 (L.rev x) g (by rw [L.back];exact j.1) (by rw [L.back];exact j.2)
  rwa [p.symm,q.symm] at r

end Marginal

end Xinghan.Plane
