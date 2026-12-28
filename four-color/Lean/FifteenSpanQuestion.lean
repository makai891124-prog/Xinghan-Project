import FifteenSpanBoundary

/-!
任意一次两点试读至多触及一个选择。任意给定的一列尚未知道的位置都可以作为目标，其余位置公开。
-/
namespace Xinghan.Marked.Contact.Span
open Q

open Edge
variable {n : Nat}

/-- A question is allowed to depend on at most one coordinate.
    No particular representation of the hidden word is made available. -/
def Focus (q : Word n → Bool) :=
  ∀ x i j, q x ≠ q (fun k => if k=i then !(x k) else x k) →
    q x ≠ q (fun k => if k=j then !(x k) else x k) → i=j

def flip (x : Word n) (i : Fin n) : Word n :=
  fun k => if k=i then !(x k) else x k

theorem neighboring (x : Word n) (i : Fin n) : x ≠ flip x i := by
  intro h
  have y := congrFun h i
  simp [flip] at y

theorem follows {q : Word n → Bool} (i : Fin n)
    (h : ∀ x y : Word n, x i = y i → q x = q y) : Focus q := by
  intro x a b m k
  have u : i=a := by
    by_cases z : i=a
    · exact z
    exact (m (h x (flip x a) (by simp [flip,z]))).elim
  have v : i=b := by
    by_cases z : i=b
    · exact z
    exact (k (h x (flip x b) (by simp [flip,z]))).elim
  exact u.symm.trans v

theorem test (e f : Edge n) : Focus (fun w => table w e f) := by
  cases e with
  | central a =>
    cases f with
    | central b =>
      intro x i k m
      exact (m rfl).elim
    | next i h =>
      apply follows i
      intro x y g
      simp only [table,cast,g]
  | next i h =>
    cases f with
    | central b =>
      apply follows i
      intro x y g
      simp only [table,cast,g]
    | next j₀ k =>
      simp only [internal]
      intro x a b m
      exact (m rfl).elim

/-- Keep exactly the information necessary to play the next round.
    The only available questions are entries of the two-dot table. -/
abbrev Query (n : Nat) := Edge n × Edge n
def sees (q : Query n) (x : Word n) := table x q.1 q.2
def probe (i : Fin n) : Query n := (central 18,next i 4)
theorem reads (i : Fin n) (x : Word n) : sees (probe i) x = x i :=
  retrieve x i

abbrev Cost (n : Nat) := Word n → Nat
def bill (q : Query n) (b : Bool) (w : Word n) : Nat := if sees q w=b then 0 else 1
def after (c : Cost n) (q : Query n) (b : Bool) : Cost n := fun x => c x + bill q b x

/-- A prefix is public. Only the suffix has to be recovered. -/
def Allowed (L : List (Fin n)) (base x : Word n) := ∀ i, i ∉ L → x i = base i

inductive Learn (e : Nat) (p : Word n → Prop) : Cost n → Nat → Prop where
  | done {c t} (h : ∀ x y, p x → p y → c x ≤ e → c y ≤ e → x=y) : Learn e p c t
  | ask {c t} (q : Query n) (h : ∀ b, Learn e p (after c q b) t) : Learn e p c (t+1)

def Learnable (L : List (Fin n)) (base : Word n) (e t : Nat) :=
  Learn e (Allowed L base) (fun _ => 0) t

end Xinghan.Marked.Contact.Span
