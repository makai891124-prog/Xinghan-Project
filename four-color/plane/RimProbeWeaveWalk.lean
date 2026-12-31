import RimProbeWeaveEnter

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

/-- J sets the direction separately for each requested reconciliation. -/
def bids (z t : S → Hue) (σ : Hue → Hue) (B : Finset S) (J : S → Prop) :=
  ∀ i ∈ B, z i ≠ t i ∧ (J i → σ (z i) = t i) ∧ (¬J i → σ (t i) = z i)

lemma bids.away (b : bids z t σ B J) (r : i ∈ B) : i ∉ paySites z t σ :=
  fun e => (b i r).1 (paySites.mem.mp e).1

lemma bids.one_way (q : ∀ i ∈ B, z i ≠ t i ∧ σ (z i) = t i) :
    bids z t σ B (fun _ => True) :=
  fun i r => ⟨(q i r).1,fun _ => (q i r).2,fun a => False.elim (a trivial)⟩

def launch (C : Finset S) (J : S → Prop) (i : S) (r : S ⊕ S) :=
  (r = .inl i ∧ (i ∈ C ∨ J i)) ∨ (r = .inr i ∧ (i ∈ C ∨ ¬ J i))

def receive (C : Finset S) (J : S → Prop) (i : S) (r : S ⊕ S) :=
  (r = .inr i ∧ (i ∈ C ∨ J i)) ∨ (r = .inl i ∧ (i ∈ C ∨ ¬ J i))

lemma launch.gate (h : i ∈ C) : launch C J i p₀ ↔ p₀ = .inl i ∨ p₀ = .inr i := by
  simp [launch,h]

lemma receive.gate (h : i ∈ C) : receive C J i p₀ ↔ p₀ = .inr i ∨ p₀ = .inl i := by
  simp [receive,h]
end Frontier

end Xinghan.Plane
