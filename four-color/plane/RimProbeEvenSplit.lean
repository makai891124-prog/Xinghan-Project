import RimProbeEvenHalf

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

theorem parityPile.same (h : allEven E x) (i : y ∈ missedOnly E x e)
    (k : z ∈ missedOnly E x e) : Even (shadeCount E y) ↔ Even (shadeCount E z) := by
  have n : shadeMix y z ∈ fixedRows E x := by
    rw [fixedRows.diff,missedOnly.mem.mp i,missedOnly.mem.mp k]
  exact (shadeCount.parity _ _ _).mp (h _ n)

theorem parityPile.whole (h : allEven E x) (e : V × V) :
    parityPile E x e = ∅ ∨ parityPile E x e = missedOnly E x e := by
  by_cases s : (parityPile E x e).Nonempty
  · right
    obtain ⟨w,i⟩ := s
    obtain ⟨k,a⟩ := parityPile.mem.mp i
    ext y
    rw [parityPile.mem]
    exact ⟨And.left,fun m => ⟨m,(parityPile.same h k m).mp a⟩⟩
  exact .inl (Finset.not_nonempty_iff_eq_empty.mp s)

end Frontier

end Xinghan.Plane
