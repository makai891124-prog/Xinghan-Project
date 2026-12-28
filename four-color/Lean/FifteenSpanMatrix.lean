import FifteenSpanLink

/-!
一次编码放任意 n 个选择。每一个选择都能读回。所有单个开口的接合类型和一个共同的非零证书都不随之改变。
-/
namespace Xinghan.Marked.Contact.Span
open Q

variable {n : Nat}
abbrev Word (n : Nat) := Fin n → Bool
inductive Edge (n : Nat) where
  | central (e : Core)
  | next (i : Fin n) (h : Slot)
  deriving DecidableEq

open Edge

def entry (w : Word n) : Edge n → Form
  | central e => root e
  | next i h => fun _ _ => output (w i) h

def cast (w : Word n) : Edge n → Pair
  | central e => core e
  | next i h => constant (output (w i) h)

def table (w : Word n) (e f : Edge n) : Bool := j (cast w e) (cast w f)

def reading (w : Word n) (e f : Edge n) :=
  echo (collect (fun s t => factor (List.ofFn w) * (entry w e s t * entry w f s t)))

theorem meaning (w : Word n) (e f : Edge n) : table w e f = true ↔ reading w e f=1 := by
  have z (a : Edge n) : cast w a = code (entry w a) := by cases a <;> rfl
  simp only [table,z,pair_read,reading,any_length,one_mul]

theorem symm (w : Word n) (e f : Edge n) : table w e f = table w f e := symmetric _ _

theorem internal (w : Word n) (i j₀ : Fin n) (h k : Slot) :
    table w (next i h) (next j₀ k)=false := constant_pair _ _

theorem stable (w : Word n) (e f : Core) :
    table w (central e) (central f) = j (core e) (core f) := rfl

theorem certificate (w : Word n) : reading w (central 18) (central 18)=1 :=
  (meaning _ _ _).mp common

theorem retrieve (w : Word n) (i : Fin n) :
    table w (central 18) (next i 4) = w i := by
  simp only [table,cast]
  cases w i <;> decide

theorem recover (w v : Word n) (h : table w = table v) : w=v := by
  funext i
  rw [← retrieve w i,← retrieve v i,h]

theorem common_entry (w : Word n) (e : Edge n) :
    row (table w) e := by
  cases e with
  | central a =>
    have z : ∀ k : Core, ∃ j₀ : Core, j (core k) (core j₀)=true := by decide
    obtain ⟨y,m⟩ := z a
    exact ⟨central y,m⟩
  | next i h =>
    have z (b : Bool) (v : Slot) :
        j (constant (output b v)) (core 18)=true ∨
        j (constant (output b v)) (core 19)=true := by
      revert b v
      decide
    rcases z (w i) h with h'|h'
    · exact ⟨central 18,h'⟩
    exact ⟨central 19,h'⟩

theorem invisible (w v : Word n) : SingleSame (table w) (table v) := by
  constructor
  · intro e
    cases e with
    | central x => rfl
    | next i h => rw [internal,internal]
  exact fun e => iff_of_true (common_entry w e) (common_entry v e)

theorem same_anywhere (w v : Word n) (port : P → Edge n) {R S T}
    (left : Root (table w) port R) (right : Root (table v) port S)
    (a : Law R) (b : Law S) (c : Law T) : Vertex R T ↔ Vertex S T :=
  same_partner (invisible w v) left right a b c

end Xinghan.Marked.Contact.Span
