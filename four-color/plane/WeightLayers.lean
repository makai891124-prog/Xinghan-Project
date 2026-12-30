import LastTerm

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {n : ℕ}

def layerTerm (k : ℤ) (B F : Fin n → Bool) : ℕ :=
  if endHeight B F = k then (signatureWeight B F).natAbs else 0

def layerMass (n : ℕ) (k : ℤ) :=
  ∑ B : Fin n → Bool, ∑ F : Fin n → Bool, layerTerm k B F

lemma sum_last_bit (g : (Fin (n+1) → Bool) → ℕ) :
    (∑ x, g x) = (∑ x : Fin n → Bool, g (putLast x true)) +
      ∑ x : Fin n → Bool, g (putLast x false) := by
  rw [←Equiv.sum_comp (Fin.snocEquiv (fun _ => Bool)) g,Fintype.sum_prod_type,
    Fintype.sum_bool]
  rfl

lemma layer_step (B F : Fin n → Bool) (b f : Bool) (k : ℤ) :
    layerTerm k (putLast B b) (putLast F f) =
      layerTerm (k + flagValue b - flagValue f) B F * (k + 2 - flagValue b - flagValue f).natAbs := by
  simp only [layerTerm,height_update,weight_update,Int.natAbs_mul]
  split
  next t =>
    rw [ite_eq_left (show endHeight B F = k + flagValue b - flagValue f by omega)]
    congr 1
    cases b with
    | false =>
      simp only [flagValue] at *
      simp at t ⊢
      congr 1
      omega
    | true =>
      simp [flagValue] at t ⊢
      congr 1
      omega
  next t =>
    rw [ite_eq_right (show endHeight B F ≠ k + flagValue b - flagValue f by omega),zero_mul]

lemma layer_split (k : ℤ) :
    layerMass (n+1) k =
    (layerMass n k * k.natAbs + layerMass n (k+1) * (k+1).natAbs) +
    (layerMass n (k-1) * (k+1).natAbs + layerMass n k * (k+2).natAbs) := by
  have u : k + 2 - 1 = k + 1 := by omega
  simp only [layerMass,sum_last_bit,layer_step,flagValue,ite_true,Bool.false_eq_true,ite_false,
    sub_zero,add_zero,u,Finset.sum_add_distrib,Finset.sum_mul,
    show k + 1 - 1 = k by omega]
  ac_rfl

end Xinghan.Plane
