import TreeFlanks

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

open Socket
variable {P Q : Socket} {o z₁ z₂ : List Digit}

variable {R H Z : Shape} {F Gs Fs Ks : List Shape}
variable {u v y₁ y₂ p q e f g : List Digit} {d : Digit}

variable {h h' : List Digit → ℤ}


lemma total3_toX (n m : ℕ) (H : Field3) :
    total3 n m H = ∑ y ∈ scripts m, ∑ a, ∑ x ∈ scripts n, H x y a := by
  rw [total3,Finset.sum_comm]
  exact Finset.sum_congr rfl (fun y _ => Finset.sum_comm)

lemma total3_toY (n m : ℕ) (H : Field3) :
    total3 n m H = ∑ x ∈ scripts n, ∑ a, ∑ y ∈ scripts m, H x y a :=
  Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

def flank (s : ℤ) (H : Field3) (x y : List Digit) (b : Digit) : ℤ :=
  rowSign x * changeSlot (H x y) b -
    rowSign x * vary (fun p => H p y b) x - s * vary (fun q => H x q b) y

theorem flank_self (n m : ℕ) (s : ℤ) (F G : Field3) :
    total3 n m (fun x y b => flank s F x y b * G x y b) =
      total3 n m (fun x y b => F x y b * flank s G x y b) := by
  simp only [flank,sub_mul,mul_sub,total3_sub]
  congr 1
  · congr 1
    · unfold total3
      refine Finset.sum_congr rfl (fun x _ => ?_)
      exact Finset.sum_congr rfl (fun y _ => slot_self _ _ _)
    rw [total3_toX,total3_toX]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    exact Finset.sum_congr rfl (fun b _ => signed_self n (fun x => F x y b) (fun x => G x y b))
  rw [total3_toY,total3_toY]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have h := congrArg (s * ·) (vary_self m (fun y => F x y b) (fun y => G x y b))
  rw [Finset.mul_sum,Finset.mul_sum] at h
  simpa only [mul_assoc,mul_left_comm,mul_comm] using h

def atSlot (T : Shape) (u : List Digit) : Field3 :=
  fun x y b => readAt T (x ++ u ++ y) b

lemma vary_mid (T : Shape) (u x y : List Digit) (b : Digit)
    (d : (x ++ u ++ y).length = deg T + 1) :
    vary (fun v => atSlot T v x y b) u =
    flank (rowSign u) (atSlot T u) x y b := by
  have h := vary_read T _ d b
  rw [vary_app,vary_app,sign_app] at h
  unfold flank atSlot
  rw [←h]
  have c := sign_square x
  simp only [mul_add,←mul_assoc,c,one_mul]
  ring

end Canopy

end Xinghan.Plane
