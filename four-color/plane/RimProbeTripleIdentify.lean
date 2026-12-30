import RimProbeTripleWheel

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

variable {γ δ η : Fin 5 → Bool}

open Xinghan.Ten
variable {J : V → Stamp} {A : Time → V → Hue}

variable {B : ℕ → V → Hue}
variable {c₀ : Hue}

variable {t : Time} {b₀ : Hue}



variable {d : ℕ} {N : ℕ → Fin 3 → V → Hue} {u₁ u₂ u₃ : Fin 3}

variable {π : Fin 3 → Fin 3}

def sameInk (N : ℕ → Fin 3 → V → Hue) (x : V) (n : ℕ) (c₀ : Hue) (i j : Fin 3) :=
  fixedHue x (N n i) (N n j) c₀

lemma fixedHue.symm (a : fixedHue x f g c₀) : fixedHue x g f c₀ :=
  fun _ h => (a _ h).symm

lemma fixedHue.trans {u : V → Hue} (a : fixedHue x f g c₀) (b : fixedHue x g u c₀) :
    fixedHue x f u c₀ := fun _ h => (a _ h).trans (b _ h)

lemma three_round (a : Injective π) (b : ∀ i, π i ≠ i) (d : u₁ ≠ u₂) :
    π u₁ = u₂ ∨ π u₂ = u₁ := by
  exact (by decide : ∀ i j k l : Fin 3, i ≠ j → k ≠ i → l ≠ j → k ≠ l →
    k = j ∨ l = i) _ _ _ _ d (b _) (b _) (fun e => d (a e))

variable [Fintype V] (A₃ : ThreeTrack R x p q β N)
include A₃

theorem ThreeTrack.identify (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (n : ℕ) (l : sameInk N x n q1 u₁ u₂) (r : sameInk N x n q2 u₁ u₂) :
    u₁ = u₂ := by
  obtain ⟨σ,a,b,e⟩ := A₃.tracks h z k
  by_contra y
  have v (i : Fin 3) : ¬agreeTwo (N n (σ i)) (N n i) x := by
    rw [← e]
    exact h.no_ten_offset z (A₃.run h z.toCriticalNet k i) n
  rcases three_round a b y with d|d
  · apply v u₁
    rw [d]
    exact fun i u => ⟨(l i u).symm,(r i u).symm⟩
  apply v u₂
  rw [d]
  exact fun i u => ⟨l i u,r i u⟩
end Frontier

end Xinghan.Plane
