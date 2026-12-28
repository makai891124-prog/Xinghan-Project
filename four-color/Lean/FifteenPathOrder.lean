import FifteenPathBudget

/-!
给出各组的位置和顺序。上界树只许问同组相邻比较和单独一位，已知的零常数可省略。该树也属于前面下界所覆盖的大类。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

variable {s : Blocks n}
abbrev Index := Nat × Nat
abbrev Reads := Index → Bool
def Legal (s : Blocks n) (x : Index) := x.2 < size s x.1

/-- Real positions of the letters, with a reference at position zero.
    One enumerates the predecessor comparisons exactly once. -/
structure Order (s : Blocks n) where
  pos : Nat → Nat → Nat
  ref : ∀ j, pos j 0=0
  localize : ∀ j k, k≤size s j → ∀ w, wire w (pos j k)=wire (keep s j w) (pos j k)
  identify : ∀ w v : Word n,
    (∀ j k, k≤size s j → wire w (pos j k)=wire v (pos j k)) → w=v
  todo : List Index
  count : todo.length=n
  elements : ∀ x, x∈todo ↔ Legal s x

def atPos (o : Order s) (w : Word n) (i k : Nat) := wire w (o.pos i k)
def compare (o : Order s) (x : Index) : Link :=
  (o.pos x.1 x.2,o.pos x.1 (x.2+1))
def readOne (o : Order s) (i k : Nat) : Link := (0,o.pos i k)

def available (o : Order s) (q : Link) :=
  (∃ x, Legal s x ∧ compare o x=q) ∨ (∃ i k, k≤size s i ∧ readOne o i k=q)

theorem stays {o : Order s} {q : Link} (h : available o q) :
    ∃ i, confined s i q := by
  rcases h with ⟨x,k,rfl⟩|⟨i,k,a,rfl⟩
  · refine ⟨x.1,fun w => ?_⟩
    unfold Legal at k
    simp only [ask,compare,o.localize x.1 x.2 (by omega) w,o.localize x.1 (x.2+1) k w]
  exact ⟨i,fun w => by simp only [ask,readOne,o.localize i k a w,wire_zero]⟩

inductive Walk (o : Order s) : Nat → Spent n → Prop where
  | done {t : Nat} {c : Spent n} (h : ∀ x y, c x ≤ 1 → c y ≤ 1 → x=y) : Walk o t c
  | askOne {t : Nat} {c : Spent n} {q : Link} (g : available o q)
      (h : ∀ b, Walk o t (step c q b)) : Walk o (t+1) c

theorem Walk.blocks {o : Order s} {t c} (h : Walk o t c) : Survey s t c := by
  induction h with
  | done r => exact Survey.done r
  | askOne g _ r =>
    obtain ⟨_,e⟩ := stays g
    exact Survey.query e r

variable {o : Order s} {c : Spent n} {j k t : Nat}

theorem askHere (a : k≤size s j)
    (z : ∀ b, Walk o t (step c (readOne o j k) b)) : Walk o (t+1) c :=
  Walk.askOne (Or.inr ⟨j,k,a,rfl⟩) z

theorem readHere (w : Word n) :
    ask w (readOne o j k)=atPos o w j k := by simp [ask,readOne,atPos,wire_zero]

theorem single {w : Word n} {b : Bool}
    (u : c w=1) (p : step c (readOne o j k) b w≤1) :
    step c (readOne o j k) b w=1 ∧ atPos o w j k=b := by
  unfold step at *
  rw [readHere] at p ⊢
  split at p <;> first | omega | (rename_i a; simp [a,u])

end Xinghan.Marked.Contact.Span.Echo.Local
