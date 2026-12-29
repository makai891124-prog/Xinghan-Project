import FifteenExchangeLaw

/-!
每一层是一对列读数，给出一份二元交替形式。以下只考虑同一个盘号集合上的同时表示。
-/
namespace Xinghan.Marked.Exchange

variable {S : Type}
variable {s : List S} {a b i j : S} {w g : S → S → Bool}
variable {u v z : S → Bool}

abbrev Layer (S : Type) := (S → Bool) × (S → Bool)

def sum : List (Layer S) → S → S → Bool
  | [], _, _ => false
  | (p,q)::l, i, j => pair p q i j ^^ sum l i j

def Realizes (s : List S) (w : S → S → Bool) (l : List (Layer S)) :=
  ∀ i ∈ s, ∀ j ∈ s, w i j = sum l i j

structure Alt (w : S → S → Bool) : Prop where
  diag : ∀ i, w i i = false
  symm : ∀ i j, w i j = w j i

def clear (w : S → S → Bool) (a b i j : S) : Bool :=
  w i j ^^ pair (w a) (w b) i j

theorem Alt.clear_pair (h : Alt w) (a b : S) : Alt (clear w a b) := by
  constructor
  · intro i; rw [clear,h.diag,pair_diag]; rfl
  intro i j
  rw [clear,clear,h.symm i j,pair_symm]

theorem left_off (h : Alt w) (k : w a b = true) (i : S) : clear w a b a i = false := by
  simp [clear,pair,h.diag,h.symm b a,k]

theorem right_off (h : Alt w) (k : w a b = true) (i : S) : clear w a b b i = false := by
  simp [clear,pair,h.diag,k]

variable {l : List (Layer S)}

theorem sum_symm (l : List (Layer S)) (i j : S) : sum l i j = sum l j i := by
  induction l with
  | nil => rfl
  | cons m l ih => rw [sum,sum,pair_symm,ih]

theorem alt_read [DecidableEq S] (t s : List S) (gs : List (List S)) :
    Alt (readPair (light t s gs)) := by
  constructor
  · intro j; simp [readPair]
  intro i j
  rw [readPair,readPair,symm_light _ _ _ i j]
  simp only [eq_comm]

end Xinghan.Marked.Exchange
