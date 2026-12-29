import FifteenNeedlePin

/-!
只在一条指定边先放一个点。其余允许位置各试零、一、二点。
把全体带标记读数相加，严格等于固定那些位置的域值为一所得的读数。
-/
namespace Xinghan.Marked.Needle

open Q

variable {E : Type} {fs : List (Star E)} {x : E} {M : List E} {b c : E → P}

variable [DecidableEq E]

/-- Each occurrence independently adds zero, one, or two dots. -/
def pool (R : Row E) : List E → Row E
  | [], d => R d
  | y::ys, d => pool R ys d + pool R ys (bump y .a d) + pool R ys (bump y .b d)

theorem partial_cons (w : x ∈ names fs) (M : List E) (d : E → P) :
    partialRead fs (x::M) d =
      partialRead fs M d + partialRead fs M (bump x .a d) +
      partialRead fs M (bump x .b d) := by
  have eq : keep fs (x::M) = fun c => keep fs M c +
      exp (P.a * c x) * keep fs M c + exp (P.b * c x) * keep fs M c := by
    funext c
    unfold keep
    rw [filter_at _ _ _ _ _ (by intro e m; rfl),choose_phase,atimes,btimes]
    change _ + exp (-P.z)*_ + exp P.z*_ = _
    simp only [show exp (-P.z)=1 from rfl,exp_zero,one_mul]
  unfold partialRead
  rw [eq,read_add,read_add,read_shift _ (names_nodup fs) x w,
    read_shift _ (names_nodup fs) x w]

theorem exact_pool (w : ∀ e ∈ M, e ∈ names fs) (d : E → P) :
    pool (score fs) M d = partialRead fs M d := by
  induction M generalizing d with
  | nil => rfl
  | cons i l ih =>
    have z := ih (fun e m => w e (List.mem_cons_of_mem _ m))
    rw [pool,partial_cons (w i List.mem_cons_self),z,z,z]

theorem odd (w : ∀ e ∈ x::M, e ∈ names fs) (m : Pins fs (x::M))
    (p : Proper fs b) (h : blank M b) (r : off fs M x) :
    pool (score fs) M (start x) = 1 :=
  (exact_pool (fun e a => w e (List.mem_cons_of_mem _ a)) _).trans (anchor w m p h r)


/-- Greedy descent on sums of *readings*. No witness occurs among the arguments. -/
def choose (R : Row E) : List E → (E → P) → (E → P)
  | [], d => d
  | y::ys, d => choose R ys <|
      if pool R ys d ≠ 0 then d
      else if pool R ys (bump y .a d) ≠ 0 then bump y .a d
      else bump y .b d

theorem choose_outside (R : Row E) (M : List E) (d : E → P) (e : E) (t : e ∉ M) :
    choose R M d e = d e := by
  induction M generalizing d with
  | nil => rfl
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at t
    rw [choose,ih _ t.2]
    split
    · rfl
    split <;> rw [bump_off t.1]

theorem choose_ok (R : Row E) (M : List E) (d : E → P) (t : pool R M d ≠ 0) :
    R (choose R M d) ≠ 0 := by
  induction M generalizing d with
  | nil => exact t
  | cons i l ih =>
    rw [choose]
    apply ih
    split
    · assumption
    next hg =>
      split
      · assumption
      next hj =>
        have a := Classical.byContradiction hg
        have b := Classical.byContradiction hj
        rw [pool,a,b,add0,zero_add] at t
        exact t

def mark (fs : List (Star E)) (M : List E) (x : E) :=
  choose (score fs) M (start x)

theorem solved (w : ∀ e ∈ x::M, e ∈ names fs) (m : Pins fs (x::M))
    (p : Proper fs b) (h : blank M b) (r : off fs M x) :
    score fs (mark fs M x) = 1 ∧ mark fs M x x = .a ∧ onlyOn (x::M) (mark fs M x) := by
  have v : x ∉ M := fun i => r b p h (h x i)
  refine ⟨(bit_ne (Z_bit _ (names_nodup fs) fs (names_cover fs) _)).mp
    (choose_ok (score fs) M (start x) ?_),?_,?_⟩
  · rw [odd w m p h r]
    exact one_nz
  · rw [mark,choose_outside _ _ _ x v,start,bump_at]
    rfl
  intro e t
  simp only [List.mem_cons,not_or] at t
  rw [mark,choose_outside _ _ _ _ t.2,start,bump_off t.1]
  rfl

end Xinghan.Marked.Needle
