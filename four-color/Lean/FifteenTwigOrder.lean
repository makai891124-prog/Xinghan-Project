import FifteenTwigFront

/-!
相邻两次读数可以交换。读数求和与总点数不依赖编号顺序。
-/
namespace Xinghan.Marked.Twig

open Q

variable {S : Type} {g : S → S → Bool} {x y z p q : S} {t v s r : List S}

theorem cross (i j : P) (a b c d e f u v w : Q) :
    step i (step j a b c) (step j d e f) (step j u v w) =
    step j (step i a d u) (step i b e v) (step i c f w) := by
  rw [step,← step_scale j,← step_scale j,← step_add j,← step_add j]
  rfl

theorem weight_perm (p : t.Perm s) (d : S → Nat) :
    timesUsed t d = timesUsed s d := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [timesUsed,timesUsed,ih]
  | swap => simp only [timesUsed]; omega
  | trans _ _ a b => exact a.trans b

variable [DecidableEq S]

theorem put_exchange (h : x ≠ y) (i j : P) (c : S → P) :
    put x i (put y j c) = put y j (put x i c) := by
  funext k
  by_cases e : k = x
  · subst k
    rw [put_at,put_off h,put_at]
  by_cases f : k = y
  · subst k
    rw [put_off e,put_at,put_at]
  rw [put_off e,put_off f,put_off f,put_off e]

theorem read_perm (p : t.Perm s) (d : S → P) (f : Row S) : read t f d = read s f d := by
  induction p generalizing f with
  | nil => rfl
  | cons x _ ih => rw [read,read,ih,ih,ih]
  | swap x y s =>
    by_cases h : y = x
    · subst y; rfl
    simp only [read,put_exchange h]
    rw [cross]
  | trans _ _ a b => exact (a _).trans (b _)

end Xinghan.Marked.Twig
