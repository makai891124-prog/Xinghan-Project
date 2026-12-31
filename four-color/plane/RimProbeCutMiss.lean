import RimProbeCutForce

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

def uncovered (E : Finset (V × V)) (x y : V → Bool) :=
  E.filter fun a => x a.1 = x a.2 ∧ y a.1 = y a.2

lemma uncovered.mem {a : V × V} :
    a ∈ uncovered E x y ↔ a ∈ E ∧ x a.1 = x a.2 ∧ y a.1 = y a.2 := by
  simp [uncovered]

lemma uncovered.bad (E : Finset (V × V)) (x y : V → Bool) :
    (uncovered E x y).card = badShade E (shadeHue x y) := by
  unfold uncovered badShade shadeHue
  congr 1

lemma uncovered.none : uncovered E x y = ∅ ↔ edgeLegal E (shadeHue x y) := by
  rw [←Finset.card_eq_zero,uncovered.bad,badShade.none]

lemma uncovered.symm (E : Finset (V × V)) (x y : V → Bool) :
    uncovered E y x = uncovered E x y := by
  ext i
  simp only [uncovered.mem]
  tauto

lemma uncovered.mix (E : Finset (V × V)) (x y : V → Bool) :
    uncovered E (shadeMix x y) x = uncovered E x y := by
  ext i
  simp only [uncovered.mem,shadeMix]
  apply and_congr_right
  intro _
  exact (by decide : ∀ a b c d : Bool,
    ((a ^^ c) = (b ^^ d) ∧ a = b) ↔ a = b ∧ c = d) _ _ _ _

theorem cutBound.one_left (h : cutBound E t) (u : E.card = 3*t)
    {e : V × V} (a : uncovered E x y = {e}) :
    ∃ r s, maximalBits E t r ∧ uncovered E r s = {e} := by
  have l : badShade E (shadeHue x y) = 1 := by rw [←uncovered.bad,a,Finset.card_singleton]
  have b : maximalBits E t x ∨ maximalBits E t y ∨ maximalBits E t (shadeMix x y) := by
    have d := shadeMix.total E x y
    have i := h x
    have j := h y
    have k := h (shadeMix x y)
    unfold maximalBits
    omega
  rcases b with k|k|k
  · exact ⟨x,y,k,a⟩
  · exact ⟨y,x,k,(uncovered.symm E x y).trans a⟩
  exact ⟨shadeMix x y,x,k,(uncovered.mix E x y).trans a⟩
end Frontier

end Xinghan.Plane
