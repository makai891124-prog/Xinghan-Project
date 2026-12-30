import RimProbeDuoPair

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x y : V} {S : Finset V}
variable {p q : Fin 5 → V} {f : V → Hue}

theorem FiveDuo.far (h : FiveDuo R S x p q) (i) :
    duoSix p q i ∉ duoSet x p := by
  have m (k) (a : k ≠ 1) : p k ∉ duoSet x p :=
    mt in_duo.mp (not_or.mpr ⟨(h.graph.simple.diff _ _ (h.fan.spoke _)).symm,h.fan.inj.ne a⟩)
  have n (k) : q k ∉ duoSet x p :=
    mt in_duo.mp (not_or.mpr ⟨(h.off k).2,(h.off k).separate h.fan (by decide)
      h.graph.toCriticalNet _⟩)
  match i with
  | 0 => exact m 4 (by decide)
  | 1 => exact m 3 (by decide)
  | 2 => exact m 2 (by decide)
  | 3 => exact n 2
  | 4 => exact n 1
  | 5 => exact m 0 (by decide)

lemma FiveDuo.sees (h : FiveDuo R S x p q) (i) :
    seesCore R (duoSet x p) (duoSix p q i) := by
  have d (k) : seesCore R (duoSet x p) (p k) :=
    ⟨x,in_duo.mpr (.inl rfl),h.fan.spoke _⟩
  match i with
  | 0 => exact d 4
  | 1 => exact d 3
  | 2 => exact d 2
  | 3 => exact ⟨p 1,in_duo.mpr (.inr rfl),(h.off 2).1.1⟩
  | 4 => exact ⟨p 1,in_duo.mpr (.inr rfl),(h.off 1).1.2⟩
  | 5 => exact d 0

variable [Fintype V]

lemma FiveDuo.links (h : FiveDuo R S x p q) (i : Fin 6) :
    R (duoSix p q i) (duoSix p q (i+1)) := by
  match i with
  | 0 => exact h.graph.simple.back _ _ (h.fan.next_five 3)
  | 1 => exact h.graph.simple.back _ _ (h.fan.next_five 2)
  | 2 => exact (h.off 2).1.2
  | 3 => exact h.graph.simple.back _ _ (outer_bridge (q:=q) (i:=1) h.fan
      (by decide) h.graph h.off h.middle)
  | 4 => exact h.graph.simple.back _ _ (h.off 1).1.1
  | 5 => exact h.graph.simple.back _ _ (h.fan.next_five 4)

lemma FiveDuo.around (h : FiveDuo R S x p q) :
    Surrounds R (duoSet x p) (duoSix p q) := by
  refine ⟨h.unique,h.far,h.sees,?_,?_⟩
  · intro i j a
    rw [← show i+1 = j from Fin.ext (by omega)]
    exact h.links _
  intro i j a b
  rw [← show i+1 = j from Fin.ext (by omega)]
  exact h.links _

end Frontier

end Xinghan.Plane
