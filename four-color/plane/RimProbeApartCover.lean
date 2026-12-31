import RimProbeApartTouch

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

variable {J : S → Prop} {C : Finset S}

theorem edgeBest.routes (m : Neighbours R) (s : CoversNames R S)
    (p : edgeBest R z t x y u v) (g : Injective σ) :
    CanUse R Quad ∨ freeRoutes R z t σ :=
  (p.discount m s g).imp_right freeBound.routes

lemma freeArc.spatial (p : plainArc R z t σ p₀ p₁) :
    traceEdge R z t σ (floorSite p₀) (floorSite p₁) ∧
      σ (readsAt z t p₀) = readsAt z t p₁ := by
  cases p with
  | first h => exact ⟨.inl h,h.2⟩
  | second h => exact ⟨.inr h,h.2⟩

theorem freeArc.clock (d : connect (freeArc R z t σ F) p₀ p₁) :
    ∃ n : ℕ, traceClock R z t σ (floorSite p₀) (floorSite p₁) n ∧
      σ^[n] (readsAt z t p₀) = readsAt z t p₁ := by
  induction d with
  | refl => exact ⟨0,.refl,rfl⟩
  | @tail i j _ e ih =>
    obtain ⟨n,k,g⟩ := ih
    cases e with
    | level l =>
      obtain ⟨q,r⟩ := spatial l
      exact ⟨n+1,.tail k ⟨q,rfl⟩,by rw [Function.iterate_succ_apply',g,r]⟩
    | across a _ => exact ⟨n,k,g.trans (paySites.mem.mp a).1⟩
    | back a _ => exact ⟨n,k,g.trans (paySites.mem.mp a).1.symm⟩
end Frontier

end Xinghan.Plane
