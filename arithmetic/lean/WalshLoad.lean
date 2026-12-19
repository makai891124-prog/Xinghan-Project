import Mathlib
import M03_FourierBooleanInfo
namespace Xinghan.WalshLoad
open DAS.MathToolkit.M03

def zero : Bool3 := ⟨false,false,false⟩
def top : Bool3 := ⟨true,true,true⟩

theorem seven (a b c d e f g : ℤ) :
    (a+b+c+d+e+f+g)^2 ≤ 7*(a*a+b*b+c*c+d*d+e*e+f*f+g*g) := by
  let t := a+b+c+d+e+f+g
  have h : 0 ≤ (7*a-t)^2 + (7*b-t)^2 + (7*c-t)^2 + (7*d-t)^2 +
      (7*e-t)^2 + (7*f-t)^2 + (7*g-t)^2 := by positivity
  dsimp [t] at h
  linarith only [h]

def active (f : Bool3 → ℤ) := sumBool3 (fun x => f x * f x) - f zero * f zero

/-- Sharp residual on the seven nonzero faces, allowing top-degree leakage. -/
theorem leakage (f : Bool3 → ℤ) :
    (f zero - walshHat3 f top)^2 ≤ 7 * active f := by
  let a := walshHat3 f
  have p := walsh3_parseval f
  have i := walsh3_inversion f zero
  have ha (s : Bool3) : chi3 s zero = 1 := by
    rcases s with ⟨x,y,z⟩
    cases x <;> cases y <;> cases z <;> decide
  simp only [ha, mul_one, sumBool3] at i
  have q := seven (a zero) (a ⟨false,false,true⟩) (a ⟨false,true,false⟩)
    (a ⟨false,true,true⟩) (a ⟨true,false,false⟩) (a ⟨true,false,true⟩) (a ⟨true,true,false⟩)
  have h : a zero + a ⟨false,false,true⟩ + a ⟨false,true,false⟩ + a ⟨false,true,true⟩ +
      a ⟨true,false,false⟩ + a ⟨true,false,true⟩ + a ⟨true,true,false⟩ =
      8 * f zero - a top := by
    exact eq_sub_iff_add_eq.mpr i
  rw [h] at q
  unfold active
  dsimp only [a,top,zero] at q ⊢
  unfold sumBool3 at p ⊢
  linarith only [q,p]

theorem absent (f : Bool3 → ℤ) (h : walshHat3 f top = 0) :
    f zero ^ 2 ≤ 7 * active f := by simpa [h] using leakage f

theorem optimal : ∃ f : Bool3 → ℤ, walshHat3 f top = 0 ∧ f zero = 7 ∧ active f = 7 := by
  exact ⟨(fun x => if x = zero then 7 else -chi3 top x),by decide⟩
end Xinghan.WalshLoad