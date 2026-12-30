import RimProbeDartDisk
import TenLift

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

def tickSeat := five_vals Shadow.Seat.q Shadow.Seat.p Shadow.Seat.t Shadow.Seat.s Shadow.Seat.r

lemma tickSeat_prev (i : Fin 5) : Shadow.next (tickSeat (i+1)) = tickSeat i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 => rfl

def zeroLine (J : V → Stamp) (x : V) (a b : V) : ℤ :=
  if a = x ∨ b = x then 0 else winding (J a) (J b)

theorem FullFan.ban_stamps (h : FullFan R x p) (z : MaximalNet R S)
    (m : ∀ v, v ≠ x → Sparse (J v)) (n : ∀ a b, omitAt R x a b → Pair (J a) (J b))
    (o : ∀ i, J (p i) = outer (tickSeat i)) : False := by
  apply h.odd_line z (W:=zeroLine J x)
  · intro a b
    by_cases e : a = x ∨ b = x
    · simp [zeroLine,e,e.symm]
    simp only [zeroLine,ite_eq_right e,ite_eq_right (mt Or.symm e)]
    exact integer_lift.skew _ _
  · intro a b c l d w
    simp only [faceLine,zeroLine,ite_eq_right (not_or_intro l.1 d.1),
      ite_eq_right (not_or_intro d.1 w.1),ite_eq_right (not_or_intro w.1 l.1)]
    exact face_zero ⟨m _ l.1,m _ d.1,m _ w.1,n _ _ l,n _ _ d,n _ _ w⟩
  · intro i
    have f (i) := (z.simple.diff _ _ (h.spoke i)).symm
    right
    rw [zeroLine,ite_eq_right (not_or_intro (f i) (f (i+1))),o,o,winding_reverse]
    exact congrArg Neg.neg (by simpa only [tickSeat_prev] using integer_lift.rim (tickSeat (i+1)))
  intro a
  simp [zeroLine]

end Frontier

end Xinghan.Plane
