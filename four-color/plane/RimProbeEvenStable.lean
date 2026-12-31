import RimProbeEvenSplit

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

theorem allEven.ratio (h : cutBound E t) (d : E.card = 3*t) (m : maximalBits E t x)
    (r : cutRepair E x e) :
    allEven E x ↔ tilted E t x e := by
  obtain ⟨y,b⟩ := r
  have k := missedOnly.mem.mpr b
  have n := missedOnly.card k
  have p := parityPile.top h d m e
  have f : 0 < (missedOnly E x e).card := Finset.card_pos.mpr ⟨_,k⟩
  unfold tilted
  constructor
  · intro a
    rcases parityPile.whole a e with u|u
    · rw [u,Finset.card_empty] at p
      omega
    rw [u] at p
    omega
  intro a z q
  by_contra i
  have l := parityPile.half q i e
  omega

theorem allEven.four (h : cutBound E t) (d : E.card = 3*t) (m : maximalBits E t x)
    (r : cutRepair E x e) :
    (fixedRows E x).card = 4 * (topPair E t x e).card ↔
      ∃ z ∈ fixedRows E x, Odd (shadeCount E z) := by
  have q := not_congr (allEven.ratio h d m r)
  unfold allEven tilted at q
  push Not at q
  simp only [Nat.odd_iff, Nat.even_iff] at q ⊢
  rw [←q]
  exact exists_congr fun i => and_congr_right fun _ => by omega

end Frontier

end Xinghan.Plane
