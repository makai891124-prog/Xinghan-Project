import FifteenMirrorGate
import FifteenMirrorPrefix

/-!
把同一张长度表也交给观察者，二步仍不足。两份不同的二步历史要到接三步才分得开。
-/
namespace Xinghan.Marked.Mirror

open Q

variable {i j k x y t : P} {s r u v w : List P}

theorem pair (i x : P) : run [i,i] x=if x=i then none else some x := by
  cases i <;> cases x <;> rfl

theorem restrict (i x : P) (s : List P) :
    run ([i,i]++s) x=some x ↔ x≠i ∧ run s x=some x := by
  rw [append,pair]
  split <;> simp_all

theorem pair_ok (i : P) : Returns [i,i] := by
  exact ⟨i + .a, by cases i <;> rfl⟩

theorem single_no (i j : P) : ¬Returns ([i,i]++[j]) := by
  rintro ⟨x,h⟩
  have e := (closed_at.mp ((restrict i x _).mp h).2).2
  rw [drift,drift,add0] at e
  exact exp_nz _ e

theorem double_ok (i j k : P) : Returns ([i,i]++[j,k]) ↔ j=k := by
  constructor
  · rintro ⟨x,h⟩
    have e := (closed_at.mp ((restrict i x _).mp h).2).2
    rw [drift,drift,drift,add0,add_eq_dark,Q.exp.injEq] at e
    exact e
  rintro rfl
  obtain ⟨x,u,v⟩ : ∃ x : P, x≠i ∧ x≠j := by
    cases i <;> cases j <;>
      first | exact ⟨.a,by decide⟩ | exact ⟨.b,by decide⟩ | exact ⟨.z,by decide⟩
  exact ⟨x,(restrict _ _ _).mpr ⟨u,by rw [pair,ite_eq_right v]⟩⟩

theorem short (i j : P) : Until 2 [i,i] [j,j] := by
  intro s h
  match s with
  | [] => exact iff_of_true (pair_ok i) (pair_ok j)
  | [k] => exact iff_of_false (single_no i k) (single_no j k)
  | [k,t] => rw [double_ok,double_ok]
  | _::_::_::_ => simp at h

theorem strict (h : i≠j) : ¬Same [i,i] [j,j] := by
  intro e
  have t := congrFun (semantic.mp e) i
  rw [pair,ite_eq_left rfl,pair,ite_eq_right h] at t
  cases t

theorem sharp : ∀ n, (∀ s r, Until n s r → Same s r) ↔ 3≤n := by
  intro n
  constructor
  · intro e
    by_cases h : 3≤n
    · exact h
    exfalso
    exact strict (i:=.z) (j:=.a) (by decide)
      (e _ _ (fun s c => short _ _ _ (by omega)))
  intro h s r e
  exact contexts.mpr (fun u a => e u (Nat.le_trans a h))

end Xinghan.Marked.Mirror
