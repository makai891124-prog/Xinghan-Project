import RimProbeCutPlanar

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

def shadeMix (x y : V → Bool) (v : V) := x v ^^ y v
def shadeHue (x y : V → Bool) (v : V) : Hue := (x v,y v)

def badShade (E : Finset (V × V)) (f : V → Hue) :=
  (E.filter (fun a => f a.1 = f a.2)).card

lemma badShade.none : badShade E f = 0 ↔ edgeLegal E f := by
  simp only [badShade,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem,
    Finset.mem_filter,not_and,edgeLegal,ne_eq]

lemma shadeMix.bit : ∀ a b c d : Bool,
    (if a ≠ b then 1 else 0) + (if c ≠ d then 1 else 0) +
    (if (a ^^ c) ≠ (b ^^ d) then 1 else 0) + 2 * (if (a,c) = (b,d) then 1 else 0) = (2:ℕ) := by
  decide

theorem shadeMix.total (E : Finset (V × V)) (x y : V → Bool) :
    shadeCount E x + shadeCount E y + shadeCount E (shadeMix x y) +
      2 * badShade E (shadeHue x y) = 2 * E.card := by
  have h := Finset.sum_congr (s₁:=E) rfl
    (fun a _ => shadeMix.bit (x a.1) (x a.2) (y a.1) (y a.2))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.mul_sum] at h
  simpa only [shadeCount,badShade,shadeMix,shadeHue,Finset.sum_boole,
      Nat.cast_id,Finset.sum_const,smul_eq_mul,mul_comm] using! h
end Frontier

end Xinghan.Plane
