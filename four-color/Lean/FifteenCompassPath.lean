import FifteenCompassBudget

/-!
不假设任意两个位置都能对读。路线可合并、折返或重复通过某个位置。存在一套逐点标定，就决定了沿任何路线的相对符号。
-/
namespace Xinghan.Marked.Compass

open Exchange DASMobius DASFoundations

variable {S : Type} {s : List S} {r a b c i j : S} {n : Nat}
variable {w v g : S → S → Bool} {f d : S → Bool}
variable {A : S → S → Prop} {x y : Bool}

def BothWays (A : S → S → Prop) := ∀ i j, A i j → A j i

inductive Route (A : S → S → Prop) (w : S → S → Bool) : S → S → Bool → Prop where
  | stay (a : S) : Route A w a a false
  | next {a b c : S} {x : Bool} : Route A w a b x → A b c → Route A w a c (x ^^ w b c)

def Reach (A : S → S → Prop) (w : S → S → Bool) (a b : S) := ∃ x, Route A w a b x

def Stable (A : S → S → Prop) (w : S → S → Bool) :=
  ∀ a x, Route A w a a x → x = false

def Solves (A : S → S → Prop) (w : S → S → Bool) (f : S → Bool) :=
  ∀ a b, A a b → (f a ^^ f b) = w a b

theorem across (h : A a b) (w : S → S → Bool) : Route A w a b (w a b) := by
  simpa only [Bool.false_xor] using Route.next (Route.stay (w := w) a) h

theorem Route.thenGo (p : Route A w a b x) (t : Route A w b c y) :
    Route A w a c (x ^^ y) := by
  induction t with
  | stay => simpa
  | next q e ih =>
    rw [← Bool.xor_assoc]
    exact Route.next ih e

theorem Route.back (g : BothWays A) (h : Alt w) (p : Route A w a b x) :
    Route A w b a x := by
  induction p with
  | stay => exact Route.stay _
  | @next v d b _ e ih =>
    rw [Bool.xor_comm,h.symm v d]
    exact (across (g _ _ e) w).thenGo ih

theorem forced (t : Solves A w f) (p : Route A w a b x) : (f a ^^ f b) = x := by
  induction p with
  | stay => simp
  | @next v d b _ e ih =>
    rw [← ih,← t _ _ e,Bool.xor_assoc,xcancel]

theorem consistent (t : Solves A w f) : Stable A w := by
  intro a x p
  rw [← forced t p,Bool.xor_self]

theorem unique (g : BothWays A) (h : Alt w) (q : Stable A w)
    (p : Route A w a b x) (t : Route A w a b y) : x = y := by
  have k := q a _ (p.thenGo (Route.back g h t))
  cases x <;> cases y <;> simp_all

end Xinghan.Marked.Compass
