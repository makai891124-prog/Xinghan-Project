import FifteenNet

/-!
不依赖平面性的一族正例。二分图在添加一条边前，把两色边反向定向。
两个待接端点若缺不同颜色，就都是无后继的端点。偏函数图的两处终点
不可能属于同一个可达盆。这给出可同时换色的一整块。
-/

namespace Xinghan.Marked

open Classical
variable {V E : Type} {s : List E} {L R : E → V} {c : E → P} {α β : P}

def Separates (s : List E) (t : E → V) (c : E → P) :=
  ∀ e ∈ s, ∀ f ∈ s, t e = t f → c e = c f → e = f

def NoOut (D : V → V → Prop) (v : V) := ∀ w, ¬ D v w

def Single (D : V → V → Prop) := ∀ x y z, D x y → D x z → y = z

inductive ComesTo (D : V → V → Prop) (z : V) : V → Prop
  | here : ComesTo D z z
  | via {u w : V} : D u w → ComesTo D z w → ComesTo D z u

theorem along_cone {D : V → V → Prop} {u w z : V} (t : Single D)
    (stop : NoOut D z) (e : D u w) : ComesTo D z u ↔ ComesTo D z w := by
  constructor
  · intro h
    cases h with
    | here => exact False.elim (stop _ e)
    | via d p => exact (t _ _ _ d e) ▸ p
  exact ComesTo.via e

theorem distinct_sinks {D : V → V → Prop} {w z : V} (k : w ≠ z) (stop : NoOut D w) :
    ¬ ComesTo D z w := by
  intro h
  cases h with
  | here => exact k rfl
  | via d _ => exact stop _ d

def arrow (s : List E) (L R : E → V) (c : E → P) (α β : P) (x y : V ⊕ V) :=
  ∃ e ∈ s, (x = .inl (L e) ∧ y = .inr (R e) ∧ c e = α) ∨
    (x = .inr (R e) ∧ y = .inl (L e) ∧ c e = β)

theorem arrow_single (l : Separates s L c) (r : Separates s R c) (α β : P) :
    Single (arrow s L R c α β) := by
  intro x y z u v
  obtain ⟨i,hi,⟨t,m,p⟩|⟨t,m,p⟩⟩ := u <;>
    obtain ⟨j,hj,⟨d,n,q⟩|⟨d,n,q⟩⟩ := v
  · have k := l i hi j hj (Sum.inl.inj (t.symm.trans d)) (p.trans q.symm)
    rw [m,n,k]
  · cases (t.symm.trans d)
  · cases (t.symm.trans d)
  have k := r i hi j hj (Sum.inr.inj (t.symm.trans d)) (p.trans q.symm)
  rw [m,n,k]

def Missing (s : List E) (t : E → V) (c : E → P) (v : V) (α : P) :=
  ∀ e ∈ s, t e = v → c e ≠ α

theorem left_stop {v : V} (l : Missing s L c v α) :
    NoOut (arrow s L R c α β) (.inl v) := by
  rintro _ ⟨e,h,⟨i,_,k⟩|⟨i,_,k⟩⟩
  · exact l e h (Sum.inl.inj i.symm) k
  cases i

theorem right_stop {v : V} (r : Missing s R c v β) :
    NoOut (arrow s L R c α β) (.inr v) := by
  rintro _ ⟨e,h,⟨i,_,k⟩|⟨i,_,k⟩⟩
  · cases i
  exact r e h (Sum.inr.inj i.symm) k

def exch (α β i : P) := if i = α then β else if i = β then α else i

theorem exch_twice (α β i : P) : exch α β (exch α β i) = i := by unfold exch; grind only

theorem exch_inj {α β i j : P} (h : exch α β i = exch α β j) : i = j := by
  rw [← exch_twice α β i,← exch_twice α β j,h]

theorem exch_left (α β : P) : exch α β α = β := by simp [exch]

theorem switch_safe {d : E → P} (h : Separates s L c) (p : V → Prop)
    (t : ∀ e ∈ s, d e = if p (L e) then exch α β (c e) else c e) : Separates s L d := by
  intro e he f hf k z
  rw [t _ he,t _ hf,k] at z
  apply h e he f hf k
  split at z
  · exact exch_inj z
  exact z

theorem synchronize_miss (l : Separates s L c) (r : Separates s R c)
    {x y : V} (u : Missing s L c x α) (w : Missing s R c y β) :
    ∃ d, Separates s L d ∧ Separates s R d ∧ Missing s L d x β ∧ Missing s R d y β := by
  let D := arrow s L R c α β
  let cone := ComesTo D (.inl x)
  let d := fun e => if cone (.inl (L e)) then exch α β (c e) else c e
  have same (e : E) (h : e ∈ s) : d e =
      if cone (.inr (R e)) then exch α β (c e) else c e := by
    have t : c e = α ∨ c e = β → (cone (.inl (L e)) ↔ cone (.inr (R e))) := by
      rintro (p|p)
      · exact along_cone (arrow_single l r α β) (left_stop u) ⟨e,h,.inl ⟨rfl,rfl,p⟩⟩
      exact (along_cone (arrow_single l r α β) (left_stop u)
        (show D (.inr (R e)) (.inl (L e)) from ⟨e,h,.inr ⟨rfl,rfl,p⟩⟩)).symm
    by_cases k : c e = α ∨ c e = β
    · simp only [d,t k]
    simp only [not_or] at k
    simp [d,exch,k.1,k.2]
  refine ⟨d,switch_safe (α := α) (β := β) l (fun v => cone (.inl v)) (fun _ _ => rfl),
    switch_safe r (fun v => cone (.inr v)) same,?_,?_⟩
  · intro e he eq t
    have k : cone (.inl (L e)) := eq.symm ▸ ComesTo.here
    have m : exch α β (c e) = β := (ite_eq_left k).symm.trans t
    exact u e he eq (exch_inj (m.trans (exch_left α β).symm))
  intro e he eq t
  have k : ¬ cone (.inr y) := distinct_sinks (by simp) (right_stop w)
  rw [same e he,eq,ite_eq_right k] at t
  exact w e he eq t

end Xinghan.Marked
