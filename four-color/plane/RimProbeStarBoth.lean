import RimProbeStarStat

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

variable [Fintype I] {Z : I → Prop} {g : V → Hue}

variable {U B : V → Prop} {w₁ w₂ w₃ : I → Hue}

def bothWays (T : Tables V) (u : I → V) (U : V → Prop) (w₁ w₂ : I → Hue) :=
  Travel T u U w₁ w₂ ∧ Travel T u U w₂ w₁

omit [LinearOrder I] [Fintype I] in
lemma bothWays.trans (r : bothWays T u U w₁ w₂) (s : bothWays T u U w₂ w₃) :
    bothWays T u U w₁ w₃ := ⟨r.1.trans s.1,s.2.trans r.2⟩

omit [LinearOrder I] [Fintype I] in
lemma bothWays.shrink (r : bothWays T u U w₁ w₂) (k : ∀ v, B v → U v) :
    bothWays T u B w₁ w₂ := ⟨r.1.restrict k,r.2.restrict k⟩

omit [LinearOrder I] [Fintype I] in
theorem bothWays.invariant (r : bothWays T u U w₁ w₂) (P : (V → Hue) → Prop)
    (b : ∀ f g : V → Hue, (∀ v, U v → g v = f v) → P f → P g) :
    weightAt u (T.filter P) w₁ = weightAt u (T.filter P) w₂ :=
  le_antisymm (r.1.weight P b) (r.2.weight P b)

theorem SealedDisk.trip (z : SealedDisk E u T) (σ : Hue ≃ Hue)
    (t : twoPosts i j (σ ∘ w₁))
    (a : otherArc i j Z) (d : ¬Z k) (c : (σ (w₁ k)).1 = false)
    (r : untilAt false Z (σ ∘ w₁) = σ ∘ w₂) :
    bothWays T u (closedAt E (u k)) w₁ w₂ := by
  have y (s : I) : (σ (w₂ s)).1 = (σ (w₁ s)).1 := by
    change ((σ ∘ w₂) s).1 = ((σ ∘ w₁) s).1
    rw [← r,untilAt]
    split <;> rfl
  have v : twoPosts i j (σ ∘ w₂) := by
    intro m
    change (σ (w₂ m)).1 = true ↔ _
    rw [y];exact t m
  have l := z.travel t a d c
  have m := z.travel v a d ((y _).trans c)
  rw [r] at l
  have e : untilAt false Z (σ ∘ w₂) = σ ∘ w₁ := by rw [← r,inverse_until]
  rw [e] at m
  exact ⟨l.rename z.rename,m.rename z.rename⟩

end Frontier

end Xinghan.Plane
