import TreeDerivation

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


lemma vary_left (l r : Shape) (x y : List Digit) (a : Digit)
    (e : x.length = deg l + 1) (i : ∀ b, vary (fun v => readAt l v b) x = changeSlot (readAt l x) b) :
    vary (fun u => readAt (fork l r) (u ++ y) a) x =
    forkAt (changeSlot (readAt l x)) (readAt r y) a := by
  have g := vary_congr (x:=x)
    (h:=fun u => readAt (fork l r) (u ++ y) a)
    (h':=fun u => forkAt (readAt l u) (readAt r y) a)
    (fun _ j => at_fork (j.trans e) _ _)
  rw [g]
  simp only [forkAt,vary_add,vary_times,i]

lemma vary_right (l r : Shape) (x y : List Digit) (a : Digit)
    (e : x.length = deg l + 1) (i : ∀ b, vary (fun v => readAt r v b) y = changeSlot (readAt r y) b) :
    rowSign x * vary (fun v => readAt (fork l r) (x ++ v) a) y =
    forkAt (signSlot (readAt l x)) (changeSlot (readAt r y)) a := by
  simp only [at_fork e,forkAt,vary_add,times_vary,i,mul_add,←mul_assoc,readAt_sign,signSlot]

/-- Changing the root is the signed sum of changes of one leaf.
    This equality includes words that the unmodified tree rejects. -/
theorem vary_read (T : Shape) (x : List Digit) (e : x.length = deg T + 1) (a : Digit) :
    vary (fun y => readAt T y a) x = changeSlot (readAt T x) a := by
  induction T generalizing x a with
  | leaf => exact vary_leaf x e a
  | fork l r il ir =>
    rw [deg] at e
    let p := x.take (deg l+1)
    let q := x.drop (deg l+1)
    have p₁ : p.length = deg l+1 := by rw [List.length_take]; omega
    have p₂ : q.length = deg r+1 := by rw [List.length_drop]; omega
    have t : x = p ++ q := (List.take_append_drop _ _).symm
    have o : readAt (fork l r) (p++q) = forkAt (readAt l p) (readAt r q) :=
      funext (at_fork p₁ q)
    rw [t,vary_app,vary_left l r p q a p₁ (il p p₁),vary_right l r p q a p₁ (ir q p₂),o,
      fork_rule]

end Canopy

end Xinghan.Plane
