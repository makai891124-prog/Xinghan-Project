import TreeDerivative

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


def along (F : List Shape) (u x : List Digit) := pulse (ForestRun F u x)

lemma forest_parts (h : x.length = deg T+1) :
    ForestRun (T :: F) (a :: u) (x++y) ↔ Run T x a ∧ ForestRun F u y := by
  constructor
  · intro g
    obtain ⟨p,q,v,w,k,e,r,s⟩ := forest_cut (F:=[T]) (Gs:=F) g
    obtain ⟨b,rfl,t⟩ := single_run.mp r
    obtain ⟨rfl,rfl⟩ := List.cons.inj k
    obtain ⟨rfl,rfl⟩ := List.append_inj e (h.trans (card_run t).symm)
    exact ⟨t,s⟩
  exact fun ⟨i,j⟩ => .head i j

lemma along_cons (h : x.length = deg T+1) (a : Digit) (u y : List Digit) :
    along (T::F) (a::u) (x ++ y) = readAt T x a * along F u y := by
  rw [along,forest_parts h,pulse_prod]
  rfl

lemma vary_out (h : x.length = deg T+1) (a : Digit) (u y : List Digit) :
    vary (fun v => along (T::F) v (x ++ y)) (a :: u) =
      changeSlot (readAt T x) a * along F u y +
      sideSign a * (readAt T x a * vary (fun v => along F v y) u) := by
  simp only [vary,along_cons h,times_vary,changeSlot,mul_assoc]

lemma vary_in (h : x.length = deg T+1) (a : Digit) (u y : List Digit) :
    vary (fun v => along (T::F) (a::u) v) (x ++ y) =
      changeSlot (readAt T x) a * along F u y +
      sideSign a * (readAt T x a * vary (fun v => along F u v) y) := by
  have e := vary_congr (x:=x)
    (h:=fun v => along (T::F) (a::u) (v ++ y))
    (h':=fun v => readAt T v a * along F u y)
    (fun _ j => along_cons (j.trans h) _ _ _)
  rw [vary_app,e,vary_times,vary_read T x h a]
  simp only [along_cons h,times_vary,←mul_assoc,readAt_sign]

theorem forest_change (F : List Shape) (u x : List Digit)
    (i : u.length = F.length) (j : x.length = width F) :
    vary (fun v => along F v x) u = vary (fun v => along F u v) x := by
  induction F generalizing u x with
  | nil =>
    rw [List.eq_nil_of_length_eq_zero i,List.eq_nil_of_length_eq_zero j]
    rfl
  | cons T F ih =>
    rw [width] at j
    have p : (x.take (deg T+1)).length = deg T+1 := by rw [List.length_take]; omega
    have q : (x.drop (deg T+1)).length = width F := by rw [List.length_drop]; omega
    cases u with
    | nil => simp at i
    | cons a u =>
      rw [List.length_cons,List.length_cons,Nat.succ_inj] at i
      rw [←List.take_append_drop (deg T+1) x,vary_out p,vary_in p,ih u _ i q]

end Canopy

end Xinghan.Plane
