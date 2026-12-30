import RimProbeFieldLines

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Polynomial
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {a b c d : Polynomial K}


variable {I : Type} {F : I → Polynomial K} {D : Finset I} {n : ℕ}
variable {H : Hue → Polynomial K}

theorem dividesOver.endpoints (h : dividesOver a d) (t : d.natDegree ≤ a.natDegree)
    (x y : K) :
    eval x d * eval y a = eval y d * eval x a := by
  by_cases v : d = 0
  · simp [v]
  obtain ⟨r,u,b,w⟩ := h
  have g := C_ne_zero.mpr u
  have l : a*b ≠ 0 := w ▸ mul_ne_zero g v
  have i := left_ne_zero_of_mul l
  have j := right_ne_zero_of_mul l
  have e := congrArg Polynomial.natDegree w
  rw [natDegree_mul g v,natDegree_C,zero_add,natDegree_mul i j] at e
  have k : b.natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero k] at w
  have z (r₁ : K) := congrArg (Polynomial.eval r₁) w
  have u₀ := z x
  have u₁ := z y
  simp only [eval_mul,eval_C] at u₀ u₁
  apply mul_left_cancel₀ u
  rw [←mul_assoc,←mul_assoc,u₀,u₁]
  ring

variable [Fintype V]

theorem SwapFamily.endpoints (h : SwapFamily E A) (s : splitLines H) {m : V → ℕ}
    (k : E.card + ∑ i, m i ≤ 3 * Fintype.card V) (x y : K) :
    let U := colourMoment E A m H
    let B := hueDelta H ^ Fintype.card V
    eval x U * eval y B = eval y U * eval x B := by
  apply (h.many s m).endpoints
  have t := colourMoment.bound s.1 E A m
  rw [(s.degree _).2]
  omega
end Frontier

end Xinghan.Plane
