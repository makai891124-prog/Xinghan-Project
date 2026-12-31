import RimProbeRiseGoal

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

theorem closestSolo.reserve_other (m : CriticalNet R S)
    (p : closestSolo R z t x y u v) (a : z x ≠ t u)
    (c : soloPaint R l u v) (b : z x ≠ l u) :
    ∃ f : gains z t l → S, Injective f ∧
      ∀ i, f i ∈ gains z l t ∧ connect (forceArc R t l) i.val (f i) := by
  apply reserve_by_closure
  intro P h
  rw [←gains.localize,←gains.reverse]
  obtain ⟨q,d⟩ := p.snd.alternate m c (U:=P) h
  apply gains.count
  apply p.other a q
  rcases d with r|r
  · rw [r];exact a
  rw [r];exact b

theorem closestSolo.pay_cycle (m : CriticalNet R S)
    (p : closestSolo R z t x y u v) (a : z x ≠ t u)
    (g : Injective σ) (b : z x ≠ σ (t u)) :
    ∃ f : gains z t (σ ∘ t) → S, Injective f ∧
      ∀ i, f i ∈ gains z (σ ∘ t) t ∧ connect (stepPaint R t σ) i.val (f i) :=
  p.reserve_other m a (p.snd.rename g) b

end Frontier

end Xinghan.Plane
