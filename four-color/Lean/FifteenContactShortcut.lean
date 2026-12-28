import FifteenContactRepeat

/-!
两扇门 1A 和 1B。上支至少开一扇，下支一扇也不开。确认一扇开门或确认下支后，余下深度至多三。
-/
namespace Xinghan.Marked.Contact.Fault

def sel : Kind := .one none
def a : Kind := .one (some .z)
def b : Kind := .one (some .a)
def c : Kind := .one (some .b)
def u : Kind := .two (some .z)
def v : Kind := .two (some .a)
def w : Kind := .two (some .b)

theorem half (x : Kind) : ask x sel = (ask x a || ask x b) := by
  cases x with
  | two l =>
    cases l with
    | none => rfl
    | some i => cases i <;> rfl
  | _ => rfl

theorem loseA (x : Kind) (h : ask x u = false) : ask x v = ask x w := by
  cases x with
  | one l =>
    have e : l = some .z := by
      have f : ¬ask (.one l) u = true := by rw [h]; decide
      simpa [u,prompt_two,behavior,varies] using f
    rw [e]
    rfl
  | _ => rfl

theorem gainA (x : Kind) (h : ask x u = true) : ask x .three = true := by
  cases x <;> first | rfl | contradiction

theorem clearLow : Clear (keep all sel false) 3 := by
  apply Clear.split u
  intro i
  apply Clear.split v
  intro j
  apply Clear.split (if i then w else .three)
  intro k
  apply Clear.done
  intro x y f g
  rcases f with ⟨⟨⟨⟨_,s⟩,m⟩,l⟩,n⟩
  rcases g with ⟨⟨⟨⟨_,t⟩,p⟩,d⟩,h⟩
  apply adaptive_upper x
  have q : ask x w = ask y w ∧ ask x .three = ask y .three := by
    cases i
    · exact ⟨(loseA x m).symm.trans ((l.trans d.symm).trans (loseA y p)),n.trans h.symm⟩
    exact ⟨n.trans h.symm,(gainA x m).trans (gainA y p).symm⟩
  intro r e
  simp only [run,← show sel = Kind.one none by rfl,s,Bool.false_eq_true,↓reduceIte,
    lowerTests,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact s.trans t.symm
  · exact q.2
  · exact m.trans p.symm
  · exact l.trans d.symm
  exact q.1

theorem clearHigh {x y : Kind} (h : ask x a = true ∨ ask x b = true)
    (ma : ask x a = ask y a) (mb : ask x b = ask y b)
    (mc : ask x c = ask y c) (mz : ask x .zero = ask y .zero) : x=y := by
  apply adaptive_upper x
  have se := (half x).trans (by rw [ma,mb,← half])
  have ht : ask x sel = true := by rw [half,Bool.or_eq_true]; exact h
  intro r e
  simp only [run,← show sel = Kind.one none by rfl,ht,↓reduceIte,
    upperTests,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact se
  · exact mz
  · exact ma
  · exact mb
  exact mc

theorem clearA : Clear (keep all a true) 3 := by
  apply Clear.split b
  intro i
  apply Clear.split c
  intro j
  apply Clear.split .zero
  intro k
  apply Clear.done
  rintro x y ⟨⟨⟨⟨_,m⟩,l⟩,n⟩,o'⟩ ⟨⟨⟨⟨_,p⟩,d⟩,h⟩,z⟩
  exact clearHigh (.inl m) (m.trans p.symm) (l.trans d.symm) (n.trans h.symm) (o'.trans z.symm)

theorem clearB (i : Bool) : Clear (keep (keep all b true) a i) 2 := by
  apply Clear.split c
  intro j
  apply Clear.split .zero
  intro k
  apply Clear.done
  rintro x y ⟨⟨⟨⟨_,m⟩,l⟩,n⟩,o'⟩ ⟨⟨⟨⟨_,p⟩,d⟩,h⟩,z⟩
  exact clearHigh (.inr m) (l.trans d.symm) (m.trans p.symm) (n.trans h.symm) (o'.trans z.symm)

end Xinghan.Marked.Contact.Fault
