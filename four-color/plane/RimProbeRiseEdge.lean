import RimProbeRiseSector

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}

theorem copyOn.fault (m : Neighbours R)
    (b : soloPaint R z x y) (c : soloPaint R t u v)
    (q : keepsArcs R z t U) (s : U x)
    (a : R i j) (k : copyOn z t U i = copyOn z t U j) :
    U u ∧ U v ∧ ((i = u ∧ j = v) ∨ (i = v ∧ j = u)) := by
  by_cases g : U i
  · rw [copyOn.in_set g] at k
    by_cases h : U j
    · rw [copyOn.in_set h] at k
      have l := c.all i j a k
      refine ⟨?_,?_,l⟩ <;> rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
    rw [copyOn.out_set h] at k
    exact False.elim (h (q _ _ g ⟨a,k⟩))
  rw [copyOn.out_set g] at k
  by_cases h : U j
  · rw [copyOn.in_set h] at k
    exact False.elim (g (q _ _ h ⟨m.back _ _ a,k.symm⟩))
  rw [copyOn.out_set h] at k
  rcases b.all _ _ a k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact False.elim (g s)
  exact False.elim (h s)

theorem copyOn.success (m : Neighbours R)
    (b : soloPaint R z x y) (c : soloPaint R t u v)
    (q : keepsArcs R z t U) (s : U x) (h : ¬ U u) :
    edgeLegal (arcPorts R S) (copyOn z t U) :=
  fun _ d k => h (copyOn.fault m b c q s (arcPorts.mem.mp d).1 k).1

end Frontier

end Xinghan.Plane
