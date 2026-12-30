import RimProbePairOnSix

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x y : V} {S : Finset V}
variable {p q : Fin 6 → V} {f : V → Hue}

theorem PairOnSix.far (h : PairOnSix R S x p q) (i) :
    sevenAround p q i ∉ coreThree x p := by
  have m (k) (a : k ≠ 4) (b : k ≠ 5) : p k ∉ coreThree x p :=
    mt in_three.mp (not_or.mpr ⟨(h.graph.simple.diff _ _ (h.fan.spoke _)).symm,
      not_or.mpr ⟨h.fan.inj.ne a,h.fan.inj.ne b⟩⟩)
  have n (k) : q k ∉ coreThree x p := by
    have d := (h.off k).separate h.fan (by decide) h.graph.toCriticalNet
    exact mt in_three.mp (not_or.mpr ⟨(h.off k).2,not_or.mpr ⟨d _,d _⟩⟩)
  match i with
  | 0 => exact m 3 (by decide) (by decide)
  | 1 => exact n 4
  | 2 => exact n 5
  | 3 => exact n 0
  | 4 => exact m 0 (by decide) (by decide)
  | 5 => exact m 1 (by decide) (by decide)
  | 6 => exact m 2 (by decide) (by decide)

lemma PairOnSix.sees (h : PairOnSix R S x p q) (i) :
    seesCore R (coreThree x p) (sevenAround p q i) := by
  have d (k) : seesCore R (coreThree x p) (p k) :=
    ⟨x,in_three.mpr (.inl rfl),h.fan.spoke _⟩
  match i with
  | 0 => exact d 3
  | 1 => exact ⟨p 4,in_three.mpr (.inr (.inl rfl)),(h.off 4).1.2⟩
  | 2 => exact ⟨p 4,in_three.mpr (.inr (.inl rfl)),(h.off 5).1.1⟩
  | 3 => exact ⟨p 5,in_three.mpr (.inr (.inr rfl)),(h.off 0).1.1⟩
  | 4 => exact d 0
  | 5 => exact d 1
  | 6 => exact d 2

variable [Fintype V]

lemma PairOnSix.links (h : PairOnSix R S x p q) (i : Fin 7) :
    R (sevenAround p q i) (sevenAround p q (i+1)) := by
  match i with
  | 0 => exact (h.off 4).1.1
  | 1 => exact outer_bridge (q:=q) (i:=4) h.fan (by decide) h.graph h.off h.left
  | 2 => exact outer_bridge (q:=q) (i:=5) h.fan (by decide) h.graph h.off h.right
  | 3 => exact h.graph.simple.back _ _ (h.off 0).1.2
  | 4 => exact h.fan.next_six 0
  | 5 => exact h.fan.next_six 1
  | 6 => exact h.fan.next_six 2

lemma PairOnSix.around (h : PairOnSix R S x p q) :
    Surrounds R (coreThree x p) (sevenAround p q) := by
  refine ⟨h.unique,h.far,h.sees,?_,?_⟩
  · intro i j a
    rw [← show i+1 = j from Fin.ext (by omega)]
    exact h.links _
  intro i j a b
  rw [← show i+1 = j from Fin.ext (by omega)]
  exact h.links _

end Frontier

end Xinghan.Plane
