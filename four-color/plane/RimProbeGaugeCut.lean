import RimProbeGaugeUnique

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

variable {M : (Fin 5 → Bool) → ℤ}

def threeSixes (R : V → V → Prop) (S : Finset V) (p : Fin 5 → V) :=
  ∀ i j : Fin 5, ∃ k : Fin 5, k ≠ i ∧ k ≠ j ∧ (friends R S (p k)).card = 6

lemma three_suffice {l : Fin 5}
    (a : i ≠ j) (b : i ≠ l) (c : j ≠ l)
    (m : (friends R S (p i)).card = 6)
    (n : (friends R S (p j)).card = 6)
    (r : (friends R S (p l)).card = 6) :
    threeSixes R S p := by
  intro u v
  by_cases s : i = u ∨ i = v
  · by_cases t : j = u ∨ j = v
    · refine ⟨l,?_,?_,r⟩ <;> grind
    exact ⟨j,not_or.mp t |>.1,not_or.mp t |>.2,n⟩
  exact ⟨i,not_or.mp s |>.1,not_or.mp s |>.2,m⟩

variable [Fintype V]

theorem FullFan.sign_cut (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (t : (holes R x).card < 5760)
    (m : (friends R S (p i)).card = 6)
    (a : 0 < viewMass (holes R x) p (afterJoint q) β)
    (b : 0 < viewMass (holes R x) p (afterJoint q) γ)
    (v : (γ (i-1) = β (i-1)) ↔ γ i = β i) :
    β = γ ∨ β = oppositeBits γ := by
  by_cases e : γ i = β i
  · exact .inl (h.two_signs z k t m a b (v.mpr e) e)
  have r : ∀ a b : Bool, a ≠ b → (!a) = b := by decide
  refine .inr (h.two_signs z k t m a ?_ (r _ _ (mt v.mp e)) (r _ _ e))
  rwa [(h.joint_views z.toCriticalNet k).mass_symm]
end Frontier

end Xinghan.Plane
