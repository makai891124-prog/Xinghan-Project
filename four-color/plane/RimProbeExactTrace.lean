import RimProbeExactFamily

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable [Fintype V]
variable {s i j : Fin 5} {r l₁ l₂ : Hue}

variable {τ : Bool}

def tracePair (R : V → V → Prop) (S : Finset V) (x : V) (p : Fin 5 → V)
    (f : V → Hue) : ℤ := signedPairs R (S.erase x) (chronicle R x p f) 0 5

theorem FullFan.trace_diff
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (u : f ∈ shadeRows R S x p q β τ) :
    tracePair R S x p f =
      volTwo R (S.erase x) f - volTwo R (S.erase x) (returnTen R x p f) := by
  have l := h.chronicle_run z.toCriticalNet k (shade_mem.mp u).1
  exact h.signed_sum z l 0 5

theorem FullFan.trace_zero
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (β : Fin 5 → Bool) (τ : Bool) :
    ∑ f ∈ shadeRows R S x p q β τ, tracePair R S x p f = 0 := by
  rw [Finset.sum_congr rfl (fun _ u => h.trace_diff z k u),Finset.sum_sub_distrib,
    h.return_sum z k β τ (volTwo R (S.erase x)),sub_self]

theorem FullFan.trace_square
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (β : Fin 5 → Bool) (τ : Bool) :
    (∑ f ∈ shadeRows R S x p q β τ, tracePair R S x p f ^ 2) =
    2 * ∑ f ∈ shadeRows R S x p q β τ, volTwo R (S.erase x) f * tracePair R S x p f := by
  have e := h.return_cross z k β τ (volTwo R (S.erase x))
  refine Eq.trans ?_ (e.trans ?_)
  · exact Finset.sum_congr rfl (fun _ u => by rw [h.trace_diff z k u])
  · exact congrArg (2 * ·) (Finset.sum_congr rfl (fun _ u => by rw [h.trace_diff z k u]))

theorem FullFan.trace_rigid
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (β : Fin 5 → Bool) (τ : Bool)
    (r : (∑ f ∈ shadeRows R S x p q β τ, volTwo R (S.erase x) f * tracePair R S x p f) ≤ 0) :
    ∀ f ∈ shadeRows R S x p q β τ, tracePair R S x p f = 0 := by
  intro f u
  have s := h.trace_square z k β τ
  have w : tracePair R S x p f ^ 2 ≤ ∑ g ∈ shadeRows R S x p q β τ, tracePair R S x p g ^ 2 :=
    Finset.single_le_sum (f:=fun g => tracePair R S x p g ^ 2) (fun _ _ => sq_nonneg _) u
  have a := sq_nonneg (tracePair R S x p f)
  have t : tracePair R S x p f ^ 2 = 0 := by omega
  rw [sq] at t
  exact (mul_eq_zero.mp t).elim id id
end Frontier

end Xinghan.Plane
