import FifteenLatitudeLayer

/-!
一层上看似分散的所有第二位由两个读数决定，选取改动点和它顺行的邻点。反推任意合格的层间传递都只能遵循同样的四态旋转。
-/
namespace Xinghan.Marked.Latitude

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)

variable {n k : Nat} {i j x y : Fin n} {r t : Fin k} {w : Color} {c : Nat → Fin n}

def stripe (l : Nat) (x : Fin n) (a : Fin n → Bool) :=
  ∀ i, base l x i=base l x (successor i) → a i ≠ a (successor i)

def extract (x : Fin n) (a : Fin n → Bool) : Color := (a x,!(a (successor x)))

theorem recovers (h : 2≤n) (x : Fin n) (w : Color) : extract x (value x w) = w := by
  simp only [extract,at_cut,at_next h,Bool.not_not]

theorem recorded {l : Nat} {a : Fin n → Bool} (h : 2≤n) (m : stripe l x a) :
    value x (extract x a) = a := by
  funext j
  generalize b : distance x j = k
  induction k generalizing j with
  | zero =>
    have eq : x=j := by
      apply Fin.ext
      simp only [distance] at b
      split at b <;> omega
    rw [← eq,at_cut]; rfl
  | succ k ih =>
    have u : j≠x := by rintro rfl; simp [distance] at b
    have v : successor (previous j) ≠ x := by rw [next_prev]; exact u
    by_cases e : previous j=x
    · rw [← next_prev j,e,at_next h,extract,Bool.not_not,← e,next_prev]
    have q := farther v
    rw [next_prev,b] at q
    have t := ih (previous j) (by omega)
    have k : base l x (previous j) = base l x (successor (previous j)) := by
      simp [base,e,v]
    have z := m _ k
    have w := along (w := extract x a) h k
    rw [next_prev] at z
    rw [t,next_prev] at w
    exact Meeting.agree_bool w z

theorem enough {l : Nat} {a b : Fin n → Bool} (h : 2≤n) (o : n%2=1)
    (s : stripe l x a) (t : stripe (l+1) y b) :
    Interlock l x y a b ↔ slope x y ∧ extract y b = advance x y (extract x a) := by
  constructor
  · intro m
    have e := must m t
    refine ⟨e,forced_turn (l:=l) h o e ?_⟩
    rw [recorded h s,recorded h t]
    exact m
  rintro ⟨e,k⟩
  have m : Interlock l x y (value x (extract x a)) (value y (extract y b)) := by
    rw [k]
    exact fun _ _ z f => steps h o e z f
  rwa [recorded h s,recorded h t] at m

end Xinghan.Marked.Latitude
