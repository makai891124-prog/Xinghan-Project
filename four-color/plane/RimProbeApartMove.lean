import RimProbeApartPanel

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

variable {C : Finset S}

variable {m n : ℕ}

lemma byLayer.merge (h : i ∈ paySites z t σ)
    (g : splitRead (fun j => byLayer R z t σ B m (.inl j))
      (fun j => byLayer R z t σ B m (.inr j)) i) (e : m < n) :
    byLayer R z t σ B n (.inl i) ∧ byLayer R z t σ B n (.inr i) := by
  by_cases a : byLayer R z t σ B m (.inl i)
  · obtain ⟨l,d,r⟩ := a
    exact ⟨⟨l,by omega,r⟩,⟨l+1,by omega,r.down h⟩⟩
  obtain ⟨l,d,r⟩ := show byLayer R z t σ B m (.inr i) from
    by_contra (fun b => g (iff_of_false a b))
  exact ⟨⟨l+1,by omega,r.up h⟩,⟨l,by omega,r⟩⟩

lemma byLayer.once (h : i ∈ paySites z t σ)
    (a : splitRead (fun j => byLayer R z t σ B m (.inl j))
      (fun j => byLayer R z t σ B m (.inr j)) i)
    (b : splitRead (fun j => byLayer R z t σ B n (.inl j))
      (fun j => byLayer R z t σ B n (.inr j)) i) : m = n := by
  rcases lt_trichotomy m n with r|r|r
  · obtain ⟨q,s⟩ := byLayer.merge h a r
    exact False.elim (b (iff_of_true q s))
  · exact r
  obtain ⟨q,s⟩ := byLayer.merge h b r
  exact False.elim (a (iff_of_true q s))

end Frontier

end Xinghan.Plane
