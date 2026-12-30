import RimProbeClockPair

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

def closedWord (T : Tables V) (p y : Fin 5 → V) (β : Fin 5 → Bool) : Prop :=
  ∀ i, ¬0 < viewMass T p y (changeBit β i)

lemma FiveViews.closed_beat (h : FiveViews E p y T)
    (d : closedWord T p y β) (t : Time) : closedWord T p y (beatAt β t) := by
  intro i
  unfold beatAt
  split
  · exact d i
  rw [changeBit_opp,h.mass_symm]
  exact d i

theorem FiveViews.unchanged (h : FiveViews E p y T) (d : closedWord T p y β)
    (a : f ∈ orbitRows T p y s β) (c : guarded T p y x f i c₀) :
    ∃ g ∈ orbitRows T p y s β, ¬sameAway x f g ∧ fixedHue x f g c₀ := by
  obtain ⟨g,r,n,e,b,t,z⟩ := c
  have u : g ∘ ringShift p s = lockB := funext fun j =>
    (congrFun b (s+j)).symm.trans ((orbit_mem.mp a).2.1 j)
  obtain ⟨γ,w⟩ := h.record r u
  have v : β = γ := by
    by_contra l
    have m : changeBit β i = γ := by
      apply changeBit_only l
      intro j q
      exact sideHue_inj _ _ _ ((orbit_at a j).symm.trans ((t j q).trans (orbit_at w j)))
    apply d i
    rw [m,← h.mass s,Int.natCast_pos]
    exact Finset.card_pos.mpr ⟨_,w⟩
  subst γ
  refine ⟨g,w,fun m => n (funext fun j => ?_),fun j _ => z j⟩
  by_cases q : j = x
  · exact q.symm ▸ e
  exact m _ q
end Frontier

end Xinghan.Plane
