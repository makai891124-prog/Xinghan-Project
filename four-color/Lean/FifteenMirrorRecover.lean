import FifteenMirrorState

/-!
从所有入口的作用唯一恢复记录。两路情形用唯一禁用的入口辨认原点，再测另一个入口是否经过交换。
-/
namespace Xinghan.Marked.Mirror

open Q

variable {i j k x y t : P} {s r u v w : List P}

variable {p q : Bool} {d e : Mark}

theorem unit_eq (h : act .unit=act d) : d=.unit := by
  cases d with
  | unit => rfl
  | void => cases congrFun h .z
  | two i _ =>
    have t := congrFun h i
    simp [act] at t
  | one i _ =>
    have t := congrFun h (i+.a)
    cases i <;> cases t

theorem void_eq (h : act .void=act d) : d=.void := by
  cases d with
  | unit => cases congrFun h .z
  | void => rfl
  | two i _ =>
    have t := congrFun h (i+.a)
    cases i <;> cases t
  | one i _ =>
    have t := congrFun h i
    simp [act] at t

theorem separate (i j k : P) (p : Bool) : act (.one i j)≠act (.two k p) := by
  intro h
  obtain ⟨x,u,v⟩ : ∃ x : P, x≠i ∧ x≠k := by
    cases i <;> cases k <;>
      first | exact ⟨.a,by decide⟩ | exact ⟨.b,by decide⟩ | exact ⟨.z,by decide⟩
  have t := congrFun h x
  simp [act,u,v] at t

theorem one_eq (h : act (.one i j)=act (.one x y)) : i=x ∧ j=y := by
  have t := congrFun h i
  by_cases r : i=x
  · subst i
    simpa [act] using t
  simp [act,r] at t

theorem two_eq (h : act (.two i p)=act (.two j q)) : i=j ∧ p=q := by
  have t := congrFun h i
  by_cases e : i=j
  · subst j
    have k := congrFun h (i+.a)
    refine ⟨rfl,?_⟩
    cases i <;> cases p <;> cases q <;> first | rfl | cases k
  simp [act,e] at t

theorem unique (h : act d=act e) : d=e := by
  cases d with
  | unit => exact (unit_eq h).symm
  | void => exact (void_eq h).symm
  | two i p =>
    cases e with
    | unit => exact unit_eq h.symm
    | void => exact void_eq h.symm
    | one _ _ => exact False.elim (separate _ _ _ _ h.symm)
    | two j q => obtain ⟨rfl,rfl⟩ := two_eq h; rfl
  | one i j =>
    cases e with
    | unit => exact unit_eq h.symm
    | void => exact void_eq h.symm
    | two _ _ => exact False.elim (separate _ _ _ _ h)
    | one x y => obtain ⟨rfl,rfl⟩ := one_eq h; rfl

theorem recorded : Same s r ↔ record s=record r := by
  rw [semantic,←record_eq,←record_eq]
  exact ⟨unique,congrArg act⟩

end Xinghan.Marked.Mirror
