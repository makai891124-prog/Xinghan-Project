import FifteenCompassLocate

/-!
任给第一问，都有两份同图构造通过全部环积和这一问，却没有共同亮点。正环情形还会把全暗和有亮点混淆。
-/
namespace Xinghan.Marked.Compass

open Exchange

inductive Slot where
  | ab
  | ac
  | bc
  deriving DecidableEq

def atSlot (v : Triple) : Slot → Bool
  | .ab => v.1
  | .ac => v.2.1
  | .bc => v.2.2

def witnesses : Slot → Triple × Triple
  | .ab => ((false,true,false),(false,false,true))
  | .ac => ((true,false,false),(false,false,true))
  | .bc => ((true,false,false),(false,true,false))

theorem fork (i : Slot) :
    let e := witnesses i
    odd e.1 = true ∧ odd e.2 = true ∧
    atSlot e.1 i = atSlot e.2 i ∧
    ∀ j, atSlot e.1 j = true → atSlot e.2 j = false := by
  cases i <;> refine ⟨rfl,rfl,rfl,?_⟩ <;> intro j <;> cases j <;> decide

def rawThree (z : Exhibit) := triple (selected z)

theorem too_soon (i : Slot) :
    ∃ a b : Exhibit, Prepared a ∧ Prepared b ∧
      SameTours threeSeats (selected a) (selected b) ∧
      odd (rawThree a) = true ∧ odd (rawThree b) = true ∧
      atSlot (rawThree a) i = atSlot (rawThree b) i ∧
      ∀ j, atSlot (rawThree a) j = true → atSlot (rawThree b) j = false := by
  obtain ⟨u,v,h,p⟩ := fork i
  refine ⟨realize (witnesses i).1,realize (witnesses i).2,
    (realize_ok _).1,(realize_ok _).1,(loop_data _ _).mpr (u.trans v.symm),?_⟩
  simp only [rawThree,select_all]
  exact ⟨u,v,h,p⟩

theorem cannot_win (i : Slot) (answer : Bool → Slot) :
    ¬ ∀ z, Prepared z → odd (rawThree z) = true →
      atSlot (rawThree z) (answer (atSlot (rawThree z) i)) = true := by
  intro k
  obtain ⟨a,b,u,v,_,p,q,e,g⟩ := too_soon i
  have bad := g _ (k a u p)
  rw [e,k b v q] at bad
  contradiction

def quietPair : Slot → Triple
  | .ab => (false,true,true)
  | .ac => (true,false,true)
  | .bc => (true,true,false)

def noneLit : Triple := (false,false,false)

theorem no_decision (i : Slot) :
    ∃ a b : Exhibit, Prepared a ∧ Prepared b ∧
      SameTours threeSeats (selected a) (selected b) ∧
      odd (rawThree a) = false ∧
      atSlot (rawThree a) i = atSlot (rawThree b) i ∧
      rawThree a = noneLit ∧ rawThree b ≠ noneLit := by
  refine ⟨realize noneLit,realize (quietPair i),(realize_ok _).1,(realize_ok _).1,?_⟩
  rw [loop_data]
  simp only [rawThree,select_all]
  cases i <;> decide

end Xinghan.Marked.Compass
