import Mathlib
import M03_FourierBooleanInfo
namespace Xinghan.ThirdOrder
open DAS.MathToolkit.M03
set_option maxHeartbeats 1200000

def a : Bool3 := ⟨true,false,false⟩
def b : Bool3 := ⟨false,true,false⟩
def c : Bool3 := ⟨false,false,true⟩
def ab : Bool3 := ⟨true,true,false⟩
def ac : Bool3 := ⟨true,false,true⟩
def top : Bool3 := ⟨true,true,true⟩
def emptySig : Bool3 := ⟨false,false,false⟩
def counts (r : ℤ) (x : Bool3) :=
  2*(3+chi3 a x)*(3+chi3 b x)*(3+chi3 c x) + r*chi3 top x

theorem signal (r : ℤ) (u : Bool3) :
    walshHat3 (counts r) u = walshHat3 (counts 0) u + r*(if top = u then 8 else 0) := by
  rw [← walsh3_orthogonality top u]
  simp only [walshHat3,counts,sumBool3]
  ring

theorem positive (r : ℤ) (h : |r| ≤ 6) (x : Bool3) : 10 ≤ counts r x := by
  rw [abs_le] at h
  rcases x with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;>
    norm_num [counts,a,b,c,top,chi3,parityDot] <;> omega

theorem invisible (u : Bool3) (h : top ≠ u) (r s : ℤ) :
    walshHat3 (counts r) u = walshHat3 (counts s) u := by
  rw [signal r u,signal s u,show (if top = u then (8:ℤ) else 0) = 0 by simp [h]]
  ring

theorem exact_data (r : ℤ) :
    walshHat3 (counts r) emptySig = 432 ∧
    walshHat3 (counts r) a = 144 ∧ walshHat3 (counts r) ab = 48 ∧
    walshHat3 (counts r) ac = 48 ∧ walshHat3 (counts r) top = 16+8*r := by
  have h : walshHat3 (counts 0) emptySig = 432 ∧
      walshHat3 (counts 0) a = 144 ∧ walshHat3 (counts 0) ab = 48 ∧
      walshHat3 (counts 0) ac = 48 ∧ walshHat3 (counts 0) top = 16 := by decide
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  rw [signal, h1, signal r a, h2, signal r ab, h3, signal r ac, h4, signal r top,h5]
  norm_num [show top ≠ emptySig by decide,show top ≠ a by decide,
    show top ≠ ab by decide,show top ≠ ac by decide]
  ring

theorem reversal :
    walshHat3 (counts 6) ab < walshHat3 (counts 6) a ∧
    walshHat3 (counts 6) ac < walshHat3 (counts 6) top ∧
    0 < walshHat3 (counts 6) ac ∧
    walshHat3 (counts 0) top < walshHat3 (counts 0) ac := by decide

theorem sign_switch : walshHat3 (counts (-3)) top < 0 ∧
    0 < walshHat3 (counts 0) top := by decide

theorem three_factor_iff (r : ℤ) :
    walshHat3 (counts r) top * walshHat3 (counts r) emptySig =
       walshHat3 (counts r) a * walshHat3 (counts r) ab ↔ r = 0 := by
  obtain ⟨h1,h2,h3,_,h4⟩ := exact_data r
  rw [h1,h2,h3,h4]
  omega

end Xinghan.ThirdOrder

