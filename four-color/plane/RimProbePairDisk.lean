import RimProbeThreePaints

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x y : V} {S : Finset V}
variable {p q : Fin 6 → V} {f : V → Hue}

variable [Fintype V]
variable {T : Tables V}

lemma PairOnSix.shut (h : PairOnSix R S x p q)
    (m : Kempe.Proper (outOf R (coreThree x p)) f) (a b c : Hue) :
    ¬triangleRoom (f ∘ sevenAround p q) a b c := by
  intro t
  obtain ⟨l,k⟩ := h.patch f a b c
  apply h.graph.failure
  apply palette_iff.mpr
  refine ⟨l,fun v w r => ?_⟩
  by_cases d : v ∈ coreThree x p
  · exact h.internal t k d r
  by_cases e : w ∈ coreThree x p
  · exact (h.internal t k e (h.graph.simple.back _ _ r)).symm
  rw [k.2.2.2 v d,k.2.2.2 w e]
  exact m ⟨r,d,e⟩

theorem PairOnSix.as_disk (h : PairOnSix R S x p q)
    (a : ∀ f ∈ T, Kempe.Proper (outOf R (coreThree x p)) f)
    (b : Stable (outOf R (coreThree x p)) T) :
    TriangleDisk (allEdges (outOf R (coreThree x p))) (sevenAround p q) T := by
  refine ⟨rim_disk (h.around.arc h.graph.simple h.graph.drawn h.joined),any_union ?_,
    fun σ _ m => b _ m _ (.inr ⟨σ,rfl⟩),fun f t => h.shut (a f t)⟩
  intro r g m i
  rw [single_switch_eq]
  exact b _ m _ (.inl ⟨r,i,rfl⟩)

theorem PairOnSix.disc (h : PairOnSix R S x p q) :
    TriangleDisk (allEdges (outOf R (coreThree x p))) (sevenAround p q)
      (validRows (allEdges (outOf R (coreThree x p)))) :=
  h.as_disk (fun _ v => rim_rows.mp v) (table_stable _)

omit [Fintype V] in
lemma erase_three
    (v : Kempe.Proper (omitAt R x) f) :
    Kempe.Proper (outOf R (coreThree x p)) f := by
  intro i j a
  exact v ⟨fun r => a.2.1 (in_three.mpr (.inl r)),fun r => a.2.2 (in_three.mpr (.inl r)),a.1⟩

end Frontier

end Xinghan.Plane
