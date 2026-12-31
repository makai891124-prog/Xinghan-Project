import RimProbeEvenTops

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable {z : V → Bool} {e j : V × V}

variable [Fintype V]

lemma missedOnly.shift (k : z ∈ fixedRows E x) (p : y ∈ missedOnly E x e) :
    shadeMix y z ∈ missedOnly E x e := by
  have f : shadeMix y z = shadeMix z y := funext fun _ => Bool.xor_comm _ _
  rw [f,missedOnly.mem,(fixedRows.keep _ _ _ _).mp k]
  exact missedOnly.mem.mp p

theorem parityPile.half (k : z ∈ fixedRows E x) (o : ¬Even (shadeCount E z)) (e : V × V) :
    (missedOnly E x e).card = 2 * (parityPile E x e).card := by
  let B := (missedOnly E x e).filter fun y => ¬Even (shadeCount E y)
  have g : (parityPile E x e).card = B.card := by
    refine Finset.card_bij (fun y _ => shadeMix y z) ?_
      (fun _ _ _ _ q => (shadeMix.cancel _ _ _).mp q) ?_
    · intro y u
      obtain ⟨a,b⟩ := parityPile.mem.mp u
      exact Finset.mem_filter.mpr ⟨missedOnly.shift k a,
        fun t => o (((shadeCount.parity _ _ _).mp t).mp b)⟩
    intro y u
    obtain ⟨a,b⟩ := Finset.mem_filter.mp u
    exact ⟨shadeMix y z,parityPile.mem.mpr ⟨missedOnly.shift k a,
      (shadeCount.parity _ _ _).mpr (iff_of_false b o)⟩,shadeMix.double z y⟩
  have f : (parityPile E x e).card + B.card = (missedOnly E x e).card :=
    Finset.card_filter_add_card_filter_not (fun y => Even (shadeCount E y))
  omega

end Frontier

end Xinghan.Plane
