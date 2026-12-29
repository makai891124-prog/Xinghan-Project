import FifteenTriplePick

/-!
第一问取标准边界。第二问固定先前域元 u，查询反向读数加上 u 倍正向读数。这仍是线性追问，恰好检出非零且不同的值。
-/
namespace Xinghan.Marked.Triple

open Q Diamond

variable {E : Type} [DecidableEq E] {s t : List E} {f g : List (Star E)} {v : Star E}
variable {d c b : E → P}

open Mode Branch

variable {w : Row E → Q} {x y : Card E}

def normal (v : Star E) (r : Row E) := r (seed v)

def ask (v : Star E) (u : Q) (r : Row E) :=
  r (fun e => -seed v e) + u * r (seed v)

theorem normal_linear (v : Star E) : Linear (normal v) := get_linear _

theorem ask_linear (v : Star E) (u : Q) : Linear (ask v u) := by
  constructor
  · intro r q
    simp only [ask,splash]
    exact swapAdd _ _ _ _
  intro a r
  simp only [ask,splash]
  rw [← massoc,prodQ u a,massoc]

theorem drops (x y : Q) : x*x + y*x ≠ 0 ↔ x ≠ 0 ∧ x ≠ y := by
  cases x with
  | dark => simp [show Q.dark = 0 from rfl]
  | exp i =>
    cases y with
    | dark => cases i <;> decide
    | exp k => cases i <;> cases k <;> decide

theorem asks_for (v : Star E) (u : Q) (s : List E) (f : List (Star E)) (d : E → P) :
    ask v u (part s (test f) d) ≠ 0 ↔
      sample s f v d ≠ 0 ∧ sample s f v d ≠ u := by
  rw [ask,reflect,drops]
  rfl

/-- One internal assignment at the minimum, with its reference reading. -/
structure Ticket (s : List E) (f : List (Star E)) (v : Star E) (a : Nat) (x : Card E) : Prop where
  price : mass s x.tag = a
  correct : normal v x.row = sample s f v x.tag
  alive : normal v x.row ≠ 0

theorem prime_ticket (h : Best s f (normal v) x) : Ticket s f v x.cost x := by
  refine ⟨h.1.symm,?_,h.2.2.1⟩
  rw [h.2.1]; rfl

theorem Ticket.of_phase {a : Nat} (q : Ticket s f v a x) :
    sample s f v x.tag = exp (Xinghan.Marked.unpack (normal v x.row)) :=
  q.correct.symm.trans (exp_unpack q.alive).symm

theorem Ticket.level {a : Nat} (q : Ticket s f v a x) :
    At s f v a (Xinghan.Marked.unpack (normal v x.row)) :=
  ⟨_,q.price,q.of_phase⟩

theorem first_min (a : Best s f (normal v) x) : Least s f v x.cost :=
  ⟨⟨_,(prime_ticket a).level⟩,a.2.2.2⟩

end Xinghan.Marked.Triple
