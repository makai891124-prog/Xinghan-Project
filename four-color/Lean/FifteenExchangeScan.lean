import FifteenExchangeLaw

/-!
若两份历史都可靠地缩为两行，从同一个成功位置读完所有单步挪点，其他位置就完全确定。
-/
namespace Xinghan.Marked.Exchange

open Q Pivot Wide

variable {S : Type} [DecidableEq S]
variable {a b c d x y : S} {l k s t : List S} {ls gs : List (List S)}

/-- Equal readings at the chosen pair and every single exchange. -/
def Window (s : List S) (a b : S) (w f : S → S → Bool) :=
  (∀ i ∈ s, readPair w a i = readPair f a i) ∧
  (∀ i ∈ s, readPair w b i = readPair f b i)

variable {w f : S → S → Bool}

theorem equal_from_window (p : TwoRows s w) (q : TwoRows s f) (ia : a ∈ s) (ib : b ∈ s)
    (k : readPair w a b = true) (agree : Window s a b w f) :
    ∀ i ∈ s, ∀ j ∈ s, readPair w i j = readPair f i j := by
  have k' := (agree.1 b ib).symm.trans k
  intro i hi j hj
  rw [forecast p ia ib k hi hj,forecast q ia ib k' hi hj,predict,predict,pair,pair,
    agree.1 i hi,agree.1 j hj,agree.2 i hi,agree.2 j hj]

theorem compare_contracted {t' : List S} {z h : List (List S)}
    (p : Exact t s ls gs) (q : Exact t' s z h)
    (m : ls.length = 2*t.length+2) (n : z.length = 2*t'.length+2)
    (ia : a ∈ s) (ib : b ∈ s)
    (k : readPair (light t s ls) a b = true)
    (e : Window s a b (light t s ls) (light t' s z)) :
    ∀ i ∈ s, ∀ j ∈ s, readPair (light t s ls) i j = readPair (light t' s z) i j :=
  equal_from_window (two_of_exact p m) (two_of_exact q n) ia ib k e

theorem extension_forbidden (p : TwoRows s w) (ia : a ∈ s) (ib : b ∈ s)
    (k : readPair w a b = true) (e : Window s a b w f)
    (ix : x ∈ s) (iy : y ∈ s) (d : readPair w x y ≠ readPair f x y) :
    ¬ TwoRows s f := fun j => d (equal_from_window p j ia ib k e x ix y iy)

end Xinghan.Marked.Exchange
