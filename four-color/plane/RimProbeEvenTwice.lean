import RimProbeEvenPaper

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Fin.CommRing Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {r w : S → Bool} {e : S × S} {i j : D}

omit [Fintype D] in
lemma arcPorts.both {A : Type} [AddCommMonoid A] (z : Neighbours R) (f : S × S → A) :
    (∑ e ∈ recordDots R S, f e) = ∑ e ∈ arcPorts R S, (f e + f e.swap) := by
  let W := arcPorts R S
  have y : recordDots R S = W ∪ W.image Prod.swap := by
    ext e
    rw [Finset.mem_union,Finset.mem_image]
    constructor
    · intro s
      rcases arcPorts.covers z s with p|p
      · exact .inl p
      · exact .inr ⟨_,p,rfl⟩
    rintro (t|⟨j,u,rfl⟩)
    · exact recordDots.mem.mpr (arcPorts.mem.mp t).1
    exact recordDots.mem.mpr (z.back _ _ (arcPorts.mem.mp u).1)
  have d : Disjoint W (W.image Prod.swap) := by
    apply Finset.disjoint_left.mpr
    intro i t l
    obtain ⟨j,u,rfl⟩ := Finset.mem_image.mp l
    exact arcPorts.single R S j u t
  have m : Injective (Prod.swap : S × S → S × S) :=
    fun _ _ h => congrArg Prod.swap h
  rw [y,Finset.sum_union d,Finset.sum_image m.injOn,Finset.sum_add_distrib]

lemma FlatPrint.both {A : Type} [AddCommMonoid A] (p : FlatPrint R S G k) (f : S × S → A) :
    (∑ i, f (p.tag i,p.tag (G.edge i))) =
      ∑ e ∈ arcPorts R S, (f e + f e.swap) := (p.sum f).trans (arcPorts.both p.simple f)

lemma FlatPrint.size (p : FlatPrint R S G k) :
    Fintype.card D = 2 * (arcPorts R S).card := by
  simpa [mul_comm] using p.both (fun _ => (1:ℕ))

end Frontier

end Xinghan.Plane
