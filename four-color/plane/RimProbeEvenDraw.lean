import RimProbeEvenTight

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

variable {e : S × S} {r w : S → Bool} {u v : S}

variable {P Q : V → Prop}


/-- Saturation and parity for the first bit alone decide whether a
    completion exists. No one-error assignment is assumed. -/
theorem arcPorts.first_bit (g : Neighbours R) (h : Drawn R) (s : CoversNames R S)
    (d : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S)
    (a : maximalBits (arcPorts R S) (S.card-2) r) :
    allEven (arcPorts R S) r ↔
      ∃ w, edgeLegal (arcPorts R S) (shadeHue r w) := by
  by_cases ns : 3 ≤ S.card
  · obtain ⟨D,ft,G,k,l,m⟩ := cheapest h
    have p : FlatPrint R S G k := ⟨g,s,l,m⟩
    exact p.equivalent (p.cubic ns d) d a
  obtain ⟨b,c⟩ := arcPorts.full_bound g h s d
  rw [Fintype.card_coe] at d
  have e : arcPorts R S = ∅ := Finset.card_eq_zero.mp (by omega)
  have p : edgeLegal (arcPorts R S) (shadeHue r r) := fun a t => (by simp [e] at t)
  exact iff_of_true (fixedRows.valid b c p) ⟨_,p⟩

theorem arcPorts.components (g : Neighbours R) (h : Drawn R) (s : CoversNames R S)
    (d : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S)
    (a : maximalBits (arcPorts R S) (S.card-2) r) :
    let E := arcPorts R S
    (∀ u : Sector (gapEdges E r), Even (shadeCount E (regionFlip (gapEdges E r) u))) ↔
      ∃ w, edgeLegal E (shadeHue r w) :=
  (allEven.regions _ _).symm.trans (arcPorts.first_bit g h s d a)

end Frontier

end Xinghan.Plane
