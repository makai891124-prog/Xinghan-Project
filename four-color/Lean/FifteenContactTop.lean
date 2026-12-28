import FifteenContactSum

/-!
从原有最高次项和真实点位许可表推得临界层的全部“能否避开”问题。
所有最高次系数为同一方向时，基域线性组合也只能给出该方向或零。
-/

namespace Xinghan.Marked.Contact
open Q

variable {n m : Nat} {D k : Int} {l : Cloud n}
  {allow : (Points n → Q) → Prop} {p : P}

def Fixed (p : P) (x : Q) := x = 0 ∨ x = exp p

theorem fixed_add {x y : Q} (u : Fixed p x) (v : Fixed p y) : Fixed p (x+y) := by
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;>
    simp [Fixed,doubleQ]

def atTop (l : Cloud n) (m : Nat) (p : P) :=
  ∃ e, leading l m e (exp p)

def varyAt (l : Cloud n) (m : Nat) (p : P) :=
  ∃ q, atTop l m q ∧ q ≠ p

theorem top_bound (h : bounded l m)
    (ray : ∀ e c, (e,c) ∈ l → wt e + m = 3*n → Fixed p c)
    (u : Powers n) (size : wt u = m) :
    Fixed p (sense l (nmul u)) := by
  induction l with
  | nil => rw [sense_nil]; exact .inl rfl
  | cons pair t ih =>
    obtain ⟨e,c⟩ := pair
    obtain ⟨under,w⟩ := h e c List.mem_cons_self
    rw [sense_mono]
    refine fixed_add ?_ (ih (bounded_tail h) (fun i r x => ray i r (List.mem_cons_of_mem _ x)))
    by_cases z0 : dotPair e u = 0
    · rw [z0,mul0]; exact .inl rfl
    have same := dot_exact _ _ (by omega) z0
    have f := fill_size e under
    rw [same] at size
    rw [same,dot_fill e under,mul1]
    exact ray e c List.mem_cons_self (by omega)

theorem pay_ray (h : bounded l m)
    (ray : ∀ e c, (e,c) ∈ l → wt e + m = 3*n → Fixed p c)
    {f : Points n → Q} (v : Pay n m f) : Fixed p (sense l f) := by
  induction v with
  | full u e => exact top_bound h ray _ e
  | low u c e => rw [sense_scale,sense_lower h u e,mul0]; exact .inl rfl
  | add _ _ x y => rw [sense_add]; exact fixed_add x y

theorem above (a₀ : Actual allow) (h : bounded l m) (x : Can (data D l allow) k p) :
    (m : Int)+k ≤ D := by
  obtain ⟨t,sz,real,r⟩ := x
  have ok := pay_inputs t fun f e => a₀.affine f (real f e)
  by_cases u : t.length < m
  · rw [pay_fewer h ok u] at r
    contradiction
  omega

theorem at_top_actual (a₀ : Actual allow) (pos : (m : Int)+k=D)
    (h : atTop l m p) : Can (data D l allow) k p := by
  obtain ⟨u,q⟩ := h
  obtain ⟨t,sz,real,tgt⟩ := actual_powers a₀ (fillThree u)
  have f := fill_size u (q.2.1 _ _ q.2.2.1).1
  have deg := q.2.2.2.1
  exact ⟨t,by omega,real,by rw [tgt,top_read q]⟩

theorem sharp (a₀ : Actual allow) (pos : (m : Int)+k=D)
    (h : bounded l m) (nd : (l.map Prod.fst).Nodup) :
    Avoid (data D l allow) k p ↔ varyAt l m p := by
  constructor
  · rintro ⟨q,⟨t,sz,real,r⟩,diff⟩
    apply Classical.byContradiction
    intro no
    have ray : ∀ e c, (e,c) ∈ l → wt e + m = 3*n → Fixed p c := by
      intro e c mem w
      cases c with
      | dark => exact Or.inl rfl
      | exp v =>
        right
        have same : v=p := Classical.byContradiction fun ne =>
          no ⟨v,⟨e,nd,h,mem,w,by intro f; contradiction⟩,ne⟩
        rw [same]
    have ok := pay_inputs t fun f e => a₀.affine f (real f e)
    rw [show t.length = m by omega] at ok
    have v := pay_ray h ray ok
    rw [r] at v
    rcases v with eq|eq
    · contradiction
    exact diff (Q.exp.inj eq)
  rintro ⟨q,x,w⟩
  exact ⟨q,at_top_actual a₀ pos x,w⟩

end Xinghan.Marked.Contact
