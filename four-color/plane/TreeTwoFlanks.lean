import TreeOutsideCount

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


lemma total3_vary (n m : ℕ) (G : List Digit → Field3) (H : Field3) (u : List Digit) :
    vary (fun v => total3 n m (fun x y b => G v x y b * H x y b)) u =
      total3 n m (fun x y b => vary (fun v => G v x y b) u * H x y b) := by
  unfold total3
  simp only [vary_sum,vary_times]

lemma total3_slot (n m : ℕ) (H : Field3) (G : List Digit → Field3) (a : Digit) :
    total3 n m (fun x y b => H x y b * vary (fun v => G v x y b) [a]) =
      changeSlot (fun t => total3 n m (fun x y b => H x y b * G [t] x y b)) a := by
  simp only [vary,mul_zero,add_zero,changeSlot,total3,Finset.mul_sum,mul_left_comm]

theorem outside_change (d : earlier P + m = deg (fit P leaf))
    (e : earlier P + u.length + m = deg R + 1) (a : Digit) (s : rowSign u = sideSign a) :
    vary (fun v => outsideCount P R m v a) u = changeSlot (outsideCount P R m u) a := by
  let X := atSlot R u
  let Y := atSlot (fit P leaf) [a]
  unfold outsideCount
  rw [total3_vary (earlier P) m (atSlot R) Y u]
  calc
    _ = total3 (earlier P) m (fun x y b => flank (rowSign u) X x y b * Y x y b) := by
      apply total3_congr
      intro x y b i j
      rw [vary_mid _ _ _ _ _ (by simp only [List.length_append,i,j,e])]
    _ = _ := by
      rw [flank_self,←total3_slot (earlier P) m X (atSlot (fit P leaf)) a]
      apply total3_congr
      intro x y b i j
      have v : rowSign [a] = rowSign u := by simp [rowSign,s]
      rw [vary_mid _ _ _ _ _ (by simp only [List.length_append,List.length_singleton,i,j]; omega),v]

end Canopy

end Xinghan.Plane
