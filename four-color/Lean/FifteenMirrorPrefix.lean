import FifteenMirrorWalk

/-!
指定一个移动原点，所有中途位置都必须避开零。可闭合恰好需要总位移为零且所有前缀漏掉至少一个域元素。
-/
namespace Xinghan.Marked.Mirror

open Q

variable {i j k x y t : P} {s r u v w : List P}

def drift : List P → Q
  | [] => 0
  | i::s => exp i + drift s

def Miss (s : List P) (q : Q) : Prop := ∀ u v, s=u++v → drift u≠q

theorem miss_zero (s : List P) : ¬Miss s 0 := fun h => h [] s rfl rfl

theorem shift_Q (k p q : Q) : k+p=q ↔ p=k+q := by
  constructor
  · intro h
    rw [←h,←assocQ,doubleQ,zero_add]
  intro h
  rw [h,←assocQ,doubleQ,zero_add]

theorem miss_step (i : P) (s : List P) (q : Q) :
    Miss (i::s) q ↔ 0≠q ∧ Miss s (exp i+q) := by
  constructor
  · intro h
    refine ⟨h [] _ rfl,?_⟩
    intro u v hv he
    apply h (i::u) v (by rw [hv,List.cons_append])
    exact (shift_Q ..).mpr he
  rintro ⟨h0,h⟩ u v hv
  cases u with
  | nil => exact h0
  | cons j u =>
    rw [List.cons_append,List.cons.injEq] at hv
    obtain ⟨rfl,hu⟩ := hv
    exact fun he => h _ _ hu ((shift_Q ..).mp he)

theorem progress : run s x=some y ↔ Miss s (exp x) ∧ exp x + drift s=exp y := by
  induction s generalizing x with
  | nil =>
    have h : Miss [] (exp x) := by
      intro u v e
      obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp e.symm
      exact (exp_nz _).symm
    simp [run,drift,h]
  | cons i s ih =>
    rw [made,miss_step,plusQ (exp i),drift,←assocQ]
    by_cases e : exp x+exp i=0
    · simp only [e,miss_zero,and_false,false_and,iff_false]
      rintro ⟨k,h,_⟩
      exact exp_nz k ((turn_add.mp h).symm.trans e)
    obtain ⟨j,he⟩ : ∃ j, exp x+exp i=exp j := by
      cases z : exp x+exp i with
      | dark => exact False.elim (e z)
      | exp k => exact ⟨k,rfl⟩
    rw [he]
    rw [and_iff_right (Ne.symm (exp_nz x))]
    simp only [turn_add,he,Q.exp.injEq,ih]
    constructor
    · rintro ⟨k,rfl,h⟩
      exact h
    intro h
    exact ⟨_,rfl,h⟩

theorem closed_at : run s x=some x ↔ Miss s (exp x) ∧ drift s=0 := by
  rw [progress,shift_Q,doubleQ]

theorem closed : Returns s ↔ drift s=0 ∧ ∃ q : Q, Miss s q := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨(closed_at.mp h).2,_,(closed_at.mp h).1⟩
  rintro ⟨h,q,t⟩
  cases q with
  | dark => exact False.elim (miss_zero _ t)
  | exp x => exact ⟨x,closed_at.mpr ⟨t,h⟩⟩

end Xinghan.Marked.Mirror
