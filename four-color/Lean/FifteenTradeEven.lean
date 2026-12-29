import FifteenTradeInverted

/-!
前三位相对零有偶数个不同。再看相对一的奇偶性，分别得到两条限制。同一位置不可能同时等于零和一。
-/
namespace Xinghan.Marked.Listen.Hear.Trade

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P}
variable {s f g : Rule} {z : Bool}

def even (x : State) := x.total=.a ∧ x.third=.z ∧ block x .z=false

theorem initial_even (h : even x) : initial .a x := by
  refine ⟨h.1.symm,?_⟩
  rw [bar_value h.1.symm,h.2.1,h.2.2]; rfl

theorem gather (h : even x) (k : even y) (v : block x .a=block y .a)
    (i : x.first=y.first) (j : x.second=y.second) : x=y :=
  build (h.1.trans k.1.symm) (core i j (h.2.2.trans k.2.2.symm) v)
    i j (h.2.1.trans k.2.1.symm)

theorem e1 (h : even x) (z : Bool) : lamp (test .a z) x=side .b (spot x z) :=
  ask1 (initial_even h) _

theorem e2 (h : even x) (z : Bool) : lamp (test .b z) x=side .a (spot x z) :=
  ask2 (initial_even h) _

theorem end_on (e : see x (on a)=see y (on a)) : lamp a x=lamp a y := (first e).1

theorem off (w : side t i=false) : i=t := by simpa [side] using w

theorem distinct (h : even x) (u : block x .a=false) : x.first≠x.second := by
  intro f
  have p := h.2.2
  simp only [block,f,Bool.xor_self,Bool.xor_false] at p u
  exact (by decide : P.z≠P.a) ((off p).symm.trans (off u))

theorem no_cross (h : even x) (u : block x .a=true)
    (f : side .b x.first=false) (g : side .a x.second=false) : False := by
  have p := h.2.2
  rw [block,off f,off g] at p u
  have aux (t : P) : ¬ ((side .z t ^^ (side .z .b ^^ side .z .a))=false ∧
      (side .a t ^^ (side .a .b ^^ side .a .a))=true) := by cases t <;> decide
  exact aux _ ⟨p,u⟩

theorem both_differ (u : i≠j) (f : side .b i=true) (g : side .b j=true) :
    side .a i= !(side .a j) := by
  revert u f g
  cases i <;> cases j <;> decide

end Xinghan.Marked.Listen.Hear.Trade
