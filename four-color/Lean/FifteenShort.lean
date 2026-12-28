import FifteenCayley

/-!
任意长的基元左乘历史都可用至多三个基元逐次左乘来复原。
先解六位的线性方程，若选了四个以上就取七个生成元中的补集。
整体符号由交换首两项或插入一个平方来调整。这里不查找单词表。
-/

namespace Xinghan.Marked

def sixFlags (a b : Trio) : List Bool :=
  [a.lo ^^ a.mid ^^ b.mid ^^ b.hi,
   a.lo ^^ b.lo ^^ b.hi,
   a.hi ^^ b.hi,
   a.lo ^^ a.hi ^^ b.lo ^^ b.mid,
   a.mid ^^ a.hi ^^ b.mid,
   a.lo ^^ a.mid ^^ a.hi ^^ b.lo]

def slim (a b : Trio) : List Trio :=
  let v := sixFlags a b ++ [false]
  let pickComplement := decide (3 < v.count true)
  (v.zip [e1,e2,e3,e4,e5,e6,e7]).filterMap fun (t,i) => if t ^^ pickComplement then some i else none

def changeSign : List Trio → List Trio
  | [] => [e1,e1]
  | [i] => [i,e1,e1]
  | x::y::s => y::x::s

def minusAction (a : Op7) := {a with neg := !a.neg}

def Suitable (w : List Trio) := match w with
  | x::y::_ => x ≠ y ∧ x ≠ e0 ∧ y ≠ e0
  | _ => True

theorem swap_units (x y : Trio) (h : x ≠ y ∧ x ≠ e0 ∧ y ≠ e0) :
    after (left7 x) (left7 y) = minusAction (after (left7 y) (left7 x)) := by
  rcases x with ⟨_|_,_|_,_|_⟩ <;> rcases y with ⟨_|_,_|_,_|_⟩ <;>
    first | rfl | exact False.elim ((by decide : ¬ (_ ≠ _ ∧ _ ≠ e0 ∧ _ ≠ e0)) h)

theorem sign_after (p q : Op7) : after p (minusAction q) = minusAction (after p q) := by
  simp [after,minusAction]

theorem flip_exact (w : List Trio) (h : Suitable w) :
    code7 (changeSign w) = minusAction (code7 w) := by
  match w with
  | [] => rfl
  | [x] =>
    change code7 ([x] ++ [e1,e1]) = _
    rw [code_append,show code7 [e1,e1] = ⟨e0,e0,true⟩ from rfl]
    simp [after,minusAction]
  | x::y::s =>
    rw [changeSign,code7,code7,code7,code7,after_assoc,after_assoc,swap_units x y h,sign_after]

theorem flip_length {w : List Trio} (h : w.length ≤ 3) : (changeSign w).length ≤ 3 := by
  match w with
  | [] => decide
  | [x] => exact Nat.le_refl _
  | _::_::_ => exact h

theorem slim_ok (a b : Trio) :
    (code7 (slim a b)).move = a ∧ (code7 (slim a b)).phase = b ∧
    (slim a b).length ≤ 3 ∧ Suitable (slim a b) := by
  rcases a with ⟨_|_,_|_,_|_⟩ <;> rcases b with ⟨_|_,_|_,_|_⟩ <;>
    exact ⟨rfl,rfl,by decide,by first | trivial | exact ⟨by decide,by decide,by decide⟩⟩

def short7 (p : Op7) :=
  let w := slim p.move p.phase
  if (code7 w).neg = p.neg then w else changeSign w

theorem short_exact (p : Op7) : code7 (short7 p) = p ∧ (short7 p).length ≤ 3 := by
  rcases p with ⟨a,b,k⟩
  obtain ⟨m,f,l,h⟩ := slim_ok a b
  simp only [short7]
  split
  next e =>
    refine ⟨?_,l⟩
    calc
      _ = Op7.mk (code7 (slim a b)).move (code7 (slim a b)).phase
          (code7 (slim a b)).neg := rfl
      _ = _ := by rw [m,f,e]
  next e =>
    refine ⟨?_,flip_length l⟩
    rw [flip_exact _ h]
    simp only [minusAction,m,f]
    cases z : (code7 (slim a b)).neg <;> cases k <;> first | rfl | exact False.elim (e z)

theorem three_sufficient (w : List Trio) :
    ∃ u : List Trio, u.length ≤ 3 ∧ ∀ x, coordRun u (vector8 x) = coordRun w (vector8 x) := by
  obtain ⟨h,k⟩ := short_exact (code7 w)
  refine ⟨_,k,fun x => ?_⟩
  rw [coord_action,coord_action,h]

theorem negative_one_letter (x y : Trio) :
    code7 [x,y] ≠ code7 [e1,e1,e1] := by
  rcases x with ⟨_|_,_|_,_|_⟩ <;> rcases y with ⟨_|_,_|_,_|_⟩ <;> decide

theorem three_sometimes_needed (u : List Trio) (h : ∀ x, run7 u x = run7 [e1,e1,e1] x) :
    3 ≤ u.length := by
  have t := (complete_action _ _).mp h
  match u with
  | [] => exact False.elim (negative_one_letter e0 e0 t)
  | [x] =>
    have k : code7 [x,e0] = code7 [x] := by
      rw [code7,show code7 [e0] = skip7 from rfl,skip_after,code7,code7,skip_after]
    exact False.elim (negative_one_letter x e0 (k.trans t))
  | [x,y] => exact False.elim (negative_one_letter x y t)
  | _::_::_::_ => simp

theorem short_le_word (u : List Trio) : (short7 (code7 u)).length ≤ u.length := by
  match u with
  | [] => decide
  | [x] => rcases x with ⟨_|_,_|_,_|_⟩ <;> decide
  | [x,y] =>
    rcases x with ⟨_|_,_|_,_|_⟩ <;> rcases y with ⟨_|_,_|_,_|_⟩ <;> decide
  | _::_::_::_ => exact Nat.le_trans (short_exact _).2 (by simp)

theorem short_minimum (p : Op7) (u : List Trio) (e : code7 u = p) :
    (short7 p).length ≤ u.length := e ▸ short_le_word u

end Xinghan.Marked
