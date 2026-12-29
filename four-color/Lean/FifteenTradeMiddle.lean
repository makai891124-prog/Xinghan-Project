import FifteenTradeCross

/-!
在第一组听见先灭后亮时，用第三个盲点决定走偶数或奇数分支。若另外两个组的三道题全灭，只可能在第二组。
-/
namespace Xinghan.Marked.Listen.Hear.Trade

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P}
variable {s f g : Rule} {z : Bool}

def interrupt := fork (bar .a .a) fun z => if z then evenFour else inverted

def mid (x : State) := initial .a x ∧ lamp (bar .a .b) x=true

theorem bright_even (h : mid x) (k : lamp (bar .a .a) x=true) : even x := by
  obtain ⟨⟨i,j⟩,m⟩ := h
  rw [bar_value i] at j m k
  have d (p : Bool) (t : P) (f : (p ^^ side .z t)=false)
      (g : (p ^^ side .b t)=true) (h : (p ^^ side .a t)=true) : t=.z ∧ p=false := by
    revert f g h; cases t <;> cases p <;> decide
  exact ⟨i.symm,d _ _ j m k⟩

theorem interrupted (h : mid x) (k : mid y)
    (e : see x interrupt=see y interrupt) : x=y := by
  rw [interrupt] at e
  obtain ⟨t,d⟩ := first e
  cases u : lamp (bar .a .a) x <;> rw [u] at d
  · exact inverted_ok (shut h.1.1 h.1.2 u) (shut k.1.1 k.1.2 (t.symm.trans u))
      h.1.1 k.1.1 d
  exact even_four (bright_even h u) (bright_even k (t.symm.trans u)) d

theorem signal {q : State} (h : lamp q x=true) : q.total=x.total := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

def screened (x : State) :=
  silentPair .z x ∧ silentPair .b x ∧ lamp (bar .a .z) x=false

def later (x : State) := screened x ∧ lamp (bar .z .a) x=false ∧ lamp (bar .a .b) x=false

theorem zero_gone (h : screened x) (e : lamp (bar .z .a) x=false) : P.z≠x.total := by
  intro t
  rw [indicates (pivot t h.1),decide_eq_true t] at e
  cases e

theorem middle_late (h : later x) (e : P.a=x.total) : late x :=
  pivot e ⟨h.1.2.2,h.2.2⟩

theorem final_side (h : later x) (v : lamp (bar .a .a) x=false) : AtSide x := by
  have n := zero_gone h.1 h.2.1
  have ze : P.a≠x.total := by
    intro t
    rw [indicates (middle_late h t),decide_eq_true t] at v
    cases v
  have e : P.b=x.total := by cases u : x.total <;> simp [u] at n ze ⊢
  exact ⟨e,pivot e h.1.2.1⟩

end Xinghan.Marked.Listen.Hear.Trade
