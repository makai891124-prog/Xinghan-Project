import RimProbeWeaveAngle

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

variable {d₁ d₂ : S → Hue} {W : S → Prop} {F H B : Finset S}

variable {T : Prop} {P : S ⊕ S → Prop} {p₀ p₁ : S ⊕ S}

def layerLock (R : V → V → Prop) (z : S → Hue) (x y : S) (σ : Hue → Hue) :=
  connect (stepPaint R z σ) x y ∧ connect (stepPaint R z σ) y x

theorem layerLock.fixed (m : Neighbours R) (b : soloPaint R z x y)
    (h : σ (z x) = z x) : layerLock R z x y σ :=
  ⟨connect_of_rel ⟨b.link,h.trans b.equal⟩,connect_of_rel
    ⟨m.back _ _ b.link,by rw [←b.equal,h]⟩⟩

theorem layerLock.or_colour (m : Neighbours R) (s : CoversNames R S)
    (b : soloPaint R z x y) (g : Injective σ) :
    layerLock R z x y σ ∨ CanUse R Quad := by
  by_cases h : crossedAll R z (σ ∘ z) x y x y
  · exact .inl ⟨h _ _ (.inl rfl) (.inr rfl),h _ _ (.inr rfl) (.inl rfl)⟩
  obtain ⟨l,_,d⟩ := (twinChoice.iff m b (b.rename g)).mpr h
  exact .inr ((arcPorts.palette m s).mp ⟨l,legalPanel.mem.mpr d⟩)

lemma sheetArc.lift_left (h : connect (stepPaint R z σ) i j) :
    connect (sheetArc R z t x y u v σ F T) (.inl i) (.inl j) := by
  induction h with
  | refl => exact connect_refl _
  | tail _ e r => exact connect_trans r (connect_of_rel (.first e))

lemma sheetArc.lift_right (h : connect (stepPaint R t σ) i j) :
    connect (sheetArc R z t x y u v σ F T) (.inr i) (.inr j) := by
  induction h with
  | refl => exact connect_refl _
  | tail _ e r => exact connect_trans r (connect_of_rel (.second e))
end Frontier

end Xinghan.Plane
