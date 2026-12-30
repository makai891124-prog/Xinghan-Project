import RimProbeFieldPorts

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {m : V → ℕ}

variable {R : V → V → Prop} {S : Finset V} {x a : V} {p : Fin 5 → V}


lemma arcPorts.covers (z : Neighbours R) {e : S × S} (u : e ∈ recordDots R S) :
    e ∈ arcPorts R S ∨ e.swap ∈ arcPorts R S := by
  have t := recordDots.mem.mp u
  have v : Fintype.equivFin S e.1 ≠ Fintype.equivFin S e.2 :=
    (Fintype.equivFin S).injective.ne (fun k => z.diff _ _ t (congrArg Subtype.val k))
  rcases lt_or_gt_of_ne v with l|l
  · exact .inl (arcPorts.mem.mpr ⟨t,l⟩)
  exact .inr (arcPorts.mem.mpr ⟨z.back _ _ t,l⟩)

lemma arcPorts.size (z : Neighbours R) (S : Finset V) :
    2 * (arcPorts R S).card = edgeEnds R S := by
  let W := arcPorts R S
  have y : recordDots R S = W ∪ W.image Prod.swap := by
    ext e
    rw [Finset.mem_union,Finset.mem_image]
    constructor
    · intro s
      rcases covers z s with p|p
      · exact .inl p
      exact .inr ⟨_,p,rfl⟩
    rintro (t|⟨j,u,rfl⟩)
    · exact recordDots.mem.mpr (mem.mp t).1
    exact recordDots.mem.mpr (z.back _ _ (mem.mp u).1)
  have d : Disjoint W (W.image Prod.swap) := by
    apply Finset.disjoint_left.mpr
    intro i t l
    obtain ⟨j,u,rfl⟩ := Finset.mem_image.mp l
    exact (mem.mp u).2.not_ge (mem.mp t).2.le
  have f : Injective (Prod.swap : S × S → S × S) :=
    fun _ _ h => congrArg Prod.swap h
  rw [←recordDots.size,y,Finset.card_union_of_disjoint d,
    Finset.card_image_of_injective _ f,two_mul]

lemma arcPorts.proper (z : Neighbours R) {f : S → Hue} :
    edgeLegal (arcPorts R S) f ↔
      ∀ a b : S, R (a : V) (b : V) → f a ≠ f b := by
  refine ⟨?_,fun u e v => u _ _ (mem.mp v).1⟩
  intro h a b k
  rcases covers z (e:=(a,b)) (recordDots.mem.mpr k) with l|l
  · exact h _ l
  exact (h _ l).symm
end Frontier

end Xinghan.Plane
