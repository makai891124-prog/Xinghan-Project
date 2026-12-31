import RimProbeApartClosed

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

variable {v₀ : V} {p : Fin 5 → V} {a₁ b₁ c₁ d₃ : Fin 5}
variable {f g : ↥(S.erase v₀) → Hue}

def onThread (L : S → S → Prop) (i j w : S) :=
  connect L i w ∧ connect L w j

def underThread (L : S → S → Prop) (i j : S) (v : V) :=
  ∃ w : S, w.val = v ∧ onThread L i j w

variable {L : ↥(S.erase v₀) → ↥(S.erase v₀) → Prop}
variable {s₁ s₂ s₃ : ↥(S.erase v₀)}

lemma underThread.walk (h : ∀ i j, L i j → R i j)
    (a : connect L s₁ s₂) (b : connect L s₂ s₃) :
    Kempe.Walk (outOf R {v₀}) (underThread L s₁ s₃) s₁ s₂ := by
  have u (i : ↥(S.erase v₀)) : i.val ∉ ({v₀} : Finset V) :=
    fun g => (Finset.mem_erase.mp i.property).1 (Finset.mem_singleton.mp g)
  induction a with
  | refl => exact .start ⟨_,rfl,connect_refl _,b⟩
  | @tail i j k e ih =>
    exact (ih (connect_trans (connect_of_rel e) b)).step
      (.inl ⟨h _ _ e,u i,u j⟩) ⟨j,rfl,connect_trans k (connect_of_rel e),b⟩

lemma underThread.complete (h : ∀ i j, L i j → R i j) (a : connect L s₁ s₂) :
    Kempe.Walk (outOf R {v₀}) (underThread L s₁ s₂) s₁ s₂ :=
  walk h a (connect_refl _)

end Frontier

end Xinghan.Plane
