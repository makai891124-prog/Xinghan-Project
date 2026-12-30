import RimProbeSpotFour

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


def twinPair (T : Tables V) (p y : Fin 5 → V) (s i j : Fin 5) (c d : Bool) :=
  (labelsOn T p s).filter fun f => f (y i) = sideHue (i-s) c ∧ f (y j) = sideHue (j-s) d

def twinMass (M : (Fin 5 → Bool) → ℤ) (i j : Fin 5) (c d : Bool) : ℤ :=
  ∑ β, if β i = c ∧ β j = d then M β else 0

theorem FiveViews.twin (h : FiveViews E p y T) (s i j : Fin 5) (c d : Bool) :
    ((twinPair T p y s i j c d).card : ℤ) = twinMass (viewMass T p y) i j c d := by
  let P := fun f : V → Hue => f (y i) = sideHue (i-s) c ∧ f (y j) = sideHue (j-s) d
  change (((labelsOn T p s).filter P).card : ℤ) = _
  have u : (((labelsOn T p s).filter P).card : ℤ) =
      ∑ f ∈ labelsOn T p s, if P f then 1 else 0 := by rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [u,h.by_label,twinMass]
  apply Finset.sum_congr rfl
  intro β _
  have b : (∑ f ∈ orbitRows T p y s β, if P f then (1:ℤ) else 0) =
      ∑ _ ∈ orbitRows T p y s β, if β i = c ∧ β j = d then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro f a
    unfold P
    have k (l : Fin 5) (m n : Bool) : sideHue l m = sideHue l n ↔ m = n :=
      ⟨sideHue_inj l m n,congrArg _⟩
    simp only [orbit_at a,k]
  rw [b,Finset.sum_const,nsmul_eq_mul,h.mass]
  split <;> simp

end Frontier

end Xinghan.Plane
