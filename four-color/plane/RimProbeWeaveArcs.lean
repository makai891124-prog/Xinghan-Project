import RimProbeWeaveBudget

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

/-- The artificial ties can be dropped under a hypothetical failure:
    then genuine colour steps already connect each marked pair. -/
theorem sheetArc.mask (b : soloPaint R z x y) (c : soloPaint R t u v)
    (g : Injective σ) (q : T ∨ CriticalNet R S)
    (d : obeys (sheetArc R z t x y u v σ F T) P) :
    pairedMask R z t x y u v σ (fun i => P (.inl i)) (fun i => P (.inr i)) := by
  have first : keepsArcs R z (σ ∘ z) (fun i => P (.inl i)) :=
    fun _ _ a h => d a (.first h)
  have second : keepsArcs R t (σ ∘ t) (fun i => P (.inr i)) :=
    fun _ _ a h => d a (.second h)
  refine ⟨first,second,?_,?_,fun h a => d a (.mark₁ h),fun h a => d a (.mark₂ h)⟩
  · rcases q with k|k
    · exact ⟨fun a => d a (.tie₁ k),fun a => d a (.tie₂ k)⟩
    obtain ⟨e,f⟩ := CriticalNet.every_step k b g
    exact ⟨fun a => first.path a e,fun a => first.path a f⟩
  rcases q with k|k
  · exact ⟨fun a => d a (.tie₃ k),fun a => d a (.tie₄ k)⟩
  obtain ⟨e,f⟩ := CriticalNet.every_step k c g
  exact ⟨fun a => second.path a e,fun a => second.path a f⟩

theorem sheetArc.sync (d : obeys (sheetArc R z t x y u v σ F T) P) :
    syncAway z t σ F (fun i => P (.inl i)) (fun i => P (.inr i)) :=
  fun _ b h => ⟨fun a => d a (.across b h),fun a => d a (.back b h)⟩
end Frontier

end Xinghan.Plane
