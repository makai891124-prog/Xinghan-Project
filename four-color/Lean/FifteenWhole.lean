import FifteenEliminate

/-!
把每个圆盘本来就有的一个因子放回乘积中。此时允许四个域值全部参加求和。
用同一个 t 平移一簇指定的坐标，是每个切片内的重排。
-/

namespace Xinghan.Marked
open Q

def fieldSum (g : Q → Q) := g 0 + g 1 + (g (.exp .a) + g (.exp .b))

theorem field_shift (g : Q → Q) (u : Q) :
    fieldSum (fun t => g (t+u)) = fieldSum g := by
  rcases u with _|(_|_|_)
  · simp [fieldSum,show Q.dark = 0 from rfl]
  · change g 1 + g 0 + (g (.exp .b) + g (.exp .a)) = fieldSum g
    rw [plusQ (g 1),plusQ (g (.exp .b))]; rfl
  · exact plusQ _ _
  · change g (.exp .b) + g (.exp .a) + (g 1 + g 0) = fieldSum g
    rw [plusQ (g (.exp .b)),plusQ (g 1)]; exact plusQ _ _

theorem field_add (f g : Q → Q) :
    fieldSum (fun i => f i + g i) = fieldSum f + fieldSum g := by
  rw [fieldSum,fieldSum,fieldSum,swapAdd (f 0),swapAdd (f (.exp .a)),swapAdd]

theorem field_scale (a : Q) (f : Q → Q) :
    fieldSum (fun t => a * f t) = a * fieldSum f := by
  simp only [fieldSum,splash]

variable {S : Type} [DecidableEq S]

def qset (x : S) (u : Q) (p : S → Q) : S → Q := fun y => if y = x then u else p y

def totalQ : List S → ((S → Q) → Q) → Q
  | [], f => f (fun _ => 1)
  | x::s, f => fieldSum fun t => totalQ s (fun p => f (qset x t p))

theorem total_add (s : List S) (f g : (S → Q) → Q) :
    totalQ s (fun p => f p + g p) = totalQ s f + totalQ s g := by
  induction s generalizing f g with
  | nil => rfl
  | cons i s ih => simp only [totalQ,ih,field_add]

theorem total_zero (s : List S) : totalQ s (fun _ => 0) = 0 := by
  induction s with
  | nil => rfl
  | cons i s ih => simp only [totalQ,ih,fieldSum,zero_add]

theorem total_constant (s : List S) (a : Q) (f : (S → Q) → Q) :
    totalQ s (fun p => a * f p) = a * totalQ s f := by
  induction s generalizing f with
  | nil => rfl
  | cons i s ih => simp only [totalQ,ih,field_scale]

theorem total_shift (s : List S) (f : (S → Q) → Q) (u : S → Q)
    (h : ∀ y, y ∉ s → u y = 0) :
    totalQ s (fun p => f (fun i => p i + u i)) = totalQ s f := by
  induction s generalizing f u with
  | nil =>
    simp only [totalQ,h _ List.not_mem_nil,add0]
  | cons x s ih =>
    let tail := qset x 0 u
    have ok : ∀ y, y ∉ s → tail y = 0 := by
      intro y m
      unfold tail qset
      split
      · rfl
      next n => exact h y (by simp [n,m])
    have eq (p : S → Q) (t : Q) :
        (fun i => qset x t p i + u i) = qset x (t+u x) (fun i => p i + tail i) := by
      funext i
      by_cases e : i = x <;> simp [qset,e,tail]
    rw [totalQ,totalQ]
    simp only [eq]
    calc
      _ = fieldSum (fun t => totalQ s (fun p => f (qset x (t+u x) p))) := by
        congr 1
        funext t
        exact ih (fun p => f (qset x (t+u x) p)) tail ok
      _ = _ := field_shift (fun t => totalQ s (fun p => f (qset x t p))) (u x)

def ray (x : S) (v : List S) (t : Q) (p : S → Q) : S → Q :=
  fun i => qset x 0 p i + if i ∈ x::v then t else 0

theorem total_ray (x : S) (v s : List S) (h : ∀ y ∈ v, y ∈ s)
    (f : (S → Q) → Q) :
    totalQ (x::s) f = totalQ s (fun p => fieldSum (fun t => f (ray x v t p))) := by
  have slide (t : Q) :
      totalQ s (fun p => f (qset x t p)) = totalQ s (fun p => f (ray x v t p)) := by
    let u := fun i => if i ∈ v then t else 0
    have e : ∀ y, y ∉ s → u y = 0 := by
      intro y hy
      exact ite_eq_right (fun g => hy (h y g))
    rw [← total_shift s (fun p => f (qset x t p)) u e]
    congr 1
    funext p
    congr 1
    funext i
    by_cases b : i = x <;> simp [ray,qset,u,b]
  rw [totalQ]
  simp only [fieldSum,slide,total_add]

end Xinghan.Marked
