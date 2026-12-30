import WeightLayers

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}

lemma level_recurrence (n k : ℕ) :
    layerMass (n+1) k =
    ((layerMass n ((k : ℤ) - 1) + layerMass n k) +
    (layerMass n k + layerMass n ((k : ℤ) + 1))) * (k+1) := by
  rw [layer_split,Int.natAbs_natCast,
    show ((k:ℤ)+1).natAbs = k+1 by omega,show ((k:ℤ)+2).natAbs = k+2 by omega]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_two]
  omega

lemma start_layer (k : ℤ) :
    layerMass 0 k = if 0 = k then 1 else 0 := by
  simp [layerMass,layerTerm,endHeight,signatureWeight]

lemma negative_layer (n : ℕ) : layerMass n (-1) = 0 := by
  induction n with
  | zero => rw [start_layer]; decide
  | succ n h =>
    rw [layer_split,h,show (-1 + 1 : ℤ).natAbs = 0 by decide]
    simp

/-- The total absolute weight grouped by the final height. -/
theorem mass_formula (n k : ℕ) :
    layerMass n k = Nat.factorial (n+1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    rw [start_layer]
    cases k <;> simp
    omega
  | succ n ih =>
    have a : layerMass n ((k:ℤ) - 1) + layerMass n k =
        Nat.factorial (n+1) * Nat.choose (n+1) k := by
      cases k with
      | zero => simpa [negative_layer] using ih 0
      | succ j =>
        rw [show ((j.succ:ℤ) - 1) = (j:ℤ) by omega,ih,ih,← Nat.mul_add,
          Nat.choose_succ_succ]
    have b : layerMass n k + layerMass n ((k:ℤ) + 1) =
        Nat.factorial (n+1) * Nat.choose (n+1) (k+1) := by
      rw [← Nat.cast_succ,ih,ih,← Nat.mul_add,Nat.choose_succ_succ]
    rw [level_recurrence,a,b,←Nat.mul_add,←Nat.choose_succ_succ,
      Nat.mul_assoc,←Nat.add_one_mul_choose_eq,Nat.factorial_succ (n+1)]
    ac_rfl

end Xinghan.Plane
