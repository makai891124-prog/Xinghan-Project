import RimProbeInternalSix

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

variable {a₁ b₁ c₁ d₁ e₁ : V}

def pullNames (m : V → V) (S K : Finset V) := S.filter (fun i => m i ∈ K)

lemma cut_pull {T : Finset V} (z : CoversNames R S) (m : V → V)
    (fixed : ∀ i ∈ T, i ∈ S ∧ m i = i)
    (c : separatedBy (quotientAdj R m) T K) :
    separatedBy R S (pullNames m S K) := by
  obtain ⟨U,s,u,v,d⟩ := c
  refine ⟨pullNames m S U,?_,?_,?_,?_⟩
  · intro i h
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    exact Finset.mem_sdiff.mpr ⟨a,fun q => (Finset.mem_sdiff.mp (s b)).2
      (Finset.mem_filter.mp q).2⟩
  · obtain ⟨i,h⟩ := u
    obtain ⟨a,b⟩ := fixed i (Finset.mem_sdiff.mp (s h)).1
    exact ⟨i,Finset.mem_filter.mpr ⟨a,b.symm ▸ h⟩⟩
  · obtain ⟨i,h⟩ := v
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h
    obtain ⟨g,f⟩ := fixed i a
    refine ⟨i,Finset.mem_sdiff.mpr ⟨g,fun t => b ?_⟩⟩
    rw [←f]
    rcases Finset.mem_union.mp t with l|l
    · have d := (Finset.mem_filter.mp l).2
      exact Finset.mem_union_left _ d
    have d := (Finset.mem_filter.mp l).2
    exact Finset.mem_union_right _ d
  intro i h j f e
  have y := (z _ _ e).2
  have a := (Finset.mem_filter.mp h).2
  have b : m j ∉ U := fun t => f (Finset.mem_filter.mpr ⟨y,t⟩)
  have r : m i ≠ m j := fun q => b (q ▸ a)
  exact Finset.mem_filter.mpr ⟨y,d _ a _ b ⟨r,i,j,e,rfl,rfl⟩⟩

def robustFive (R : V → V → Prop) (S : Finset V) :=
  ∀ K ⊆ S, K.card ≤ 4 → ¬separatedBy R S K

lemma pull_fused (z : CriticalNet R S) (e : R v w)
    (c : separatedBy (quotientAdj R (fuse v w)) (S.erase v) K) :
    ∃ J ⊆ S, separatedBy R S J ∧
      (J ⊆ K ∨ (v ∈ J ∧ w ∈ J ∧ J ⊆ insert v K)) := by
  let m := fuse v w
  let J := pullNames m S K
  have fixed (i) (a : i ∈ S.erase v) : i ∈ S ∧ m i = i :=
    ⟨(Finset.mem_erase.mp a).2,ite_eq_right (Finset.mem_erase.mp a).1⟩
  refine ⟨J,Finset.filter_subset _ _,cut_pull z.names m fixed c,?_⟩
  have h (i) (a : i ∈ J) (n : i ≠ v) : i ∈ K := by
    have b : m i = i := ite_eq_right n
    exact b ▸ (Finset.mem_filter.mp a).2
  by_cases g : v ∈ J
  · have p : w ∈ K := (show m v = w from fuse_here _ _) ▸ (Finset.mem_filter.mp g).2
    have q : m w = w := fuse_there _ _
    refine .inr ⟨g,Finset.mem_filter.mpr ⟨(z.names _ _ e).2,q.symm ▸ p⟩,?_⟩
    intro i a
    exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr (h i a))
  exact .inl (fun i a => h i a (fun r => g (r ▸ a)))

end Frontier

end Xinghan.Plane
