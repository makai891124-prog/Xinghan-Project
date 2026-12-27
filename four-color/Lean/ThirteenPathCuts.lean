import ThirteenPathMove

/-! 可以暂停的五级步行。若同级而符号相反，则每道有向切口有相同的奇数净量。 -/

namespace Xinghan.Joint

open Classical

variable {V : Type} {R : V → V → Prop} {F M : V → Int} {a b : V} {es : List (V × V)}

structure FiveWalk (R : V → V → Prop) (F M : V → Int) : Prop where
  bound : ∀ a, 0 ≤ F a ∧ F a < 5
  move : ∀ a b, R a b → SameOrNext (F a) (F b) (M a) (M b)

noncomputable def ringCut (F : V → Int) (k : Int) (a b : V) : Int :=
  unitOf (F a = k ∧ F b = (k+1)%5) - unitOf (F b = k ∧ F a = (k+1)%5)

noncomputable def ringStep (F : V → Int) (a b : V) : Int :=
  5 * ringCut F 4 a b + F b - F a

theorem FiveWalk.single (h : FiveWalk R F M) (e : R a b) :
    -1 ≤ ringStep F a b ∧ ringStep F a b ≤ 1 ∧
    (ringStep F a b + M a - M b) % 2 = 0 := by
  have u := h.bound a
  have v := h.bound b
  have z := h.move a b e
  simp only [ringStep,ringCut,unitOf,SameOrNext,OneTick] at *
  grind only

theorem FiveWalk.record (h : FiveWalk R F M) (t : Travel R a b es) :
    -(es.length : Int) ≤ lineSum (ringStep F) es ∧ lineSum (ringStep F) es ≤ es.length ∧
    (lineSum (ringStep F) es + M a - M b) % 2 = 0 := by
  induction t with
  | here => simp [lineSum]
  | next e t ih =>
    have := h.single e
    rw [line_cons,List.length_cons]
    omega

theorem FiveWalk.cut (h : FiveWalk R F M) (e : R a b) (k : Int)
    (l : 0 ≤ k) (r : k < 5) :
    5 * ringCut F k a b = ringStep F a b + (F a-k-1)%5 - (F b-k-1)%5 := by
  have u := h.bound a
  have v := h.bound b
  have z := h.move a b e
  simp only [ringStep,ringCut,unitOf,SameOrNext] at *
  grind only

theorem FiveWalk.total (h : FiveWalk R F M) (t : Travel R a b es)
    (k : Int) (l : 0 ≤ k) (r : k < 5) :
    5 * lineSum (ringCut F k) es =
      lineSum (ringStep F) es + (F a-k-1)%5 - (F b-k-1)%5 := by
  induction t with
  | here => simp [lineSum]
  | next e t ih =>
    have := h.cut e k l r
    rw [line_cons,line_cons]
    omega

theorem FiveWalk.odd (h : FiveWalk R F M) (t : Travel R a b es)
    (eq : F a = F b) (ne : OneTick (M a - M b)) :
    ∃ n : Int, n % 2 = 1 ∧ 5*n.natAbs ≤ es.length ∧
      lineSum (ringStep F) es = 5*n ∧ ∀ k : Int, 0 ≤ k → k < 5 → lineSum (ringCut F k) es = n := by
  have v := h.total t 4 (by omega) (by omega)
  have d := h.record t
  unfold OneTick at ne
  refine ⟨lineSum (ringCut F 4) es,by omega,by omega,by omega,fun k p q => ?_⟩
  have := h.total t k p q
  omega

end Xinghan.Joint
