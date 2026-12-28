import FifteenSpanCounts

/-!
位置分层。给每段内部的边补全邻接，连真正不相邻的也允许一步通过，故实际的边路径全被包含。相隔至多 r 层的全部读数，恰好能知道前 r 个选择。
-/
namespace Xinghan.Marked.Contact.Span
open Q

open Edge
variable {n : Nat}

def levelOf : Edge n → Nat
  | central _ => 0
  | next i _ => i.val+1

def entryAt (i : Fin n) (p : P) : Edge n :=
  if h : i.val = 0 then
    central (match p with | .z => 4 | .a => 0 | .b => 8)
  else next ⟨i.val-1,by omega⟩ (match p with | .z => 2 | .a => 3 | .b => 6)

theorem entry_level (i : Fin n) (p : P) : levelOf (entryAt i p) = i.val := by
  unfold entryAt
  split <;> simp only [levelOf] <;> omega

theorem entry_value (w : Word n) (i : Fin n) (p : P) :
    cast w (entryAt i p) = constant (exp p) := by
  unfold entryAt
  split
  · cases p <;> rfl
  simp only [cast]
  generalize w _ = bit
  cases p <;> cases bit <;> rfl

/-- Retain even unused potential adjacencies inside each whole piece. -/
inductive Belongs (i : Fin n) : Edge n → Prop where
  | input (p) : Belongs i (entryAt i p)
  | localEdge (h) : Belongs i (next i h)

inductive Step : Edge n → Edge n → Prop where
  | initial (a b) : Step (central a) (central b)
  | piece (i : Fin n) {e f} (a : Belongs i e) (b : Belongs i f) : Step e f

inductive Path : Edge n → Edge n → Nat → Prop where
  | stay (a) : Path a a 0
  | hop {a b c k} (x : Step a b) (p : Path b c k) : Path a c (k+1)

theorem layer {i : Fin n} {e} (h : Belongs i e) :
    levelOf e = i.val ∨ levelOf e = i.val+1 := by
  cases h with
  | input p => exact .inl (entry_level i p)
  | localEdge k => exact .inr rfl

def Near (r : Nat) (e f : Edge n) :=
  levelOf e ≤ levelOf f+r ∧ levelOf f ≤ levelOf e+r

theorem neighbors {e f : Edge n} (h : Step e f) : Near 1 e f := by
  cases h with
  | initial => simp [Near,levelOf]
  | piece i a b =>
    have u := layer a
    have v := layer b
    unfold Near
    omega

theorem within {r e f} (h : Path (n:=n) e f r) : Near r e f := by
  induction h with
  | stay => simp [Near]
  | hop a _ ih =>
    have b := neighbors a
    simp only [Near] at ih b ⊢
    omega

def Prefix (w v : Word n) (r : Nat) := ∀ i : Fin n, i.val < r → w i = v i

theorem nearby {r e f} {w v : Word n} (pref : Prefix w v r) (loc : Near r e f) :
    table w e f = table v e f := by
  cases e with
  | central a =>
    cases f with
    | central b => rfl
    | next i h =>
      simp only [Near,levelOf] at loc
      simp only [table,cast,pref i (by omega)]
  | next i h =>
    cases f with
    | central b =>
      simp only [Near,levelOf] at loc
      simp only [table,cast,pref i (by omega)]
    | next j₀ k => rw [internal,internal]

theorem short_path {r d e f} {w v : Word n}
    (pref : Prefix w v r) (path : Path e f d) (h : d ≤ r) :
    table w e f = table v e f := by
  apply nearby pref
  have g := within path
  unfold Near at *
  omega

theorem all_short_iff (w v : Word n) (r : Nat) :
    (∀ e f, Near r e f → table w e f = table v e f) ↔ Prefix w v r := by
  constructor
  · intro h i s
    rw [← retrieve w i,← retrieve v i]
    apply h
    simp only [Near,levelOf];omega
  exact fun g _ _ z => nearby g z

end Xinghan.Marked.Contact.Span
