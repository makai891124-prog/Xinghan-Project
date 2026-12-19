import SoleAncestor

namespace Xinghan.Pedigree
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force Recede Near
open scoped Classical
variable {S P : ℕ → Prop} {x y u v r s t p q m n k h B H a b l M : ℕ}
variable {U V F T J Z : Finset ℕ}


def UnseenBelow (P : ℕ → Prop) (m H : ℕ) :=
  ∀ y < H, P y → ¬Drain y m

theorem Entry.unseen (q : Entry P (fun z => z=m) M) :
    UnseenBelow P m M :=
  fun y h p d => q.least _ h p ⟨m,rfl,d⟩

theorem first_contact (a : Terminal m) (q : Entry P (fun z => z=m) M) :
    Only m M ∨ ∃ t, Drain M t ∧ Fracture m t ∧
      ∀ s < M, Drain s t → ¬P s := by
  by_cases j : Only m M
  · exact .inl j
  obtain ⟨_,rfl,d⟩ := q.lands
  obtain ⟨t,b,f⟩ := (mixed_iff a).mp ⟨d,j⟩
  refine .inr ⟨t,b,f,?_⟩
  exact fun s l e p => Entry.unseen q _ l p (descend e (exit_mixed f.exit).1)

theorem transfer (p : UnseenBelow P m H) (k : y < H) (i : P y)
    (x0 : Only m x) (e : Fall r x) (f : Fall r y) : Fracture m r :=
  ⟨x,y,e,f,x0,p _ k i⟩

theorem fan (a : Root m) (p : UnseenBelow P m H) (k : y < H) (i : P y)
    (d : Drain x m) (e : Fall r x) (f : Fall r y)
    (u : Ground x) (v : Ground y) :
    Hill.Exit m r ∧ CanJoin x y ∧ ¬CanJoin m y ∧
      (∃ t < r, Drain x t ∧ Fracture m t) := by
  have g := Hill.terminal a.1 a.2
  have z : Both m x := ⟨d,fun w => w.not_ground (by have := a.1;omega) u⟩
  obtain ⟨t,b,j⟩ := (mixed_iff g).mp z
  exact ⟨⟨_,_,e,f,d,p _ k i⟩,⟨_,u,v⟩,fun j' =>
    p _ k i ((Only.terminal g).criterion.mp j'),_,(drains_le b).trans_lt e.lt,b,j⟩

def Clear (B r : ℕ) := ∀ x ≤ B, Fall r x → Ground x

theorem higher (c : Clear B r) (j : ¬JoinAt r) :
    ∃ x > B, Fall r x ∧ ¬Ground x := by
  by_contra! v
  refine j ?_
  intro x y e f
  have t : ∀ z, Fall r z → Ground z := by
    intro z k
    rcases le_or_gt z B with h|h
    · exact c _ h k
    exact v _ h k
  exact ⟨0,t _ e,t _ f⟩

theorem clear_join (c : Clear B r) (g : ∀ x > B, Ground x) : JoinAt r := by
  by_contra n
  obtain ⟨x,h,_,p⟩ := higher c n
  exact p (g x h)

theorem fixed_failures (U : Finset ℕ) (h : ∀ r ∈ U, ∃ y < H, Fall r y ∧ P y) :
    ∀ r ∈ U, ∀ m, UnseenBelow P m H →
      (∃ x, Fall r x ∧ Only m x) → Fracture m r := by
  rintro r t m l ⟨x,e,b⟩
  obtain ⟨y,k,j,g⟩ := h r t
  exact transfer l k g b e j

theorem rich (d : ℕ → ℕ) {s t h : ℕ} (a : s + U.card * h ≤ ∑ x ∈ U, d x)
    (b : ∑ x ∈ U, d x ^ 2 ≤ t) :
    s^2 ≤ (U.filter (fun x => h < d x)).card * t := by
  let W := U.filter (fun x => h < d x)
  have m : ∑ x ∈ U, d x ≤ ∑ x ∈ U, ((if h < d x then d x else 0) + h) := by
    refine sum_le_sum ?_
    intro x _
    split <;> omega
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at m
  have l : s ≤ ∑ x ∈ W, d x := Nat.le_of_add_le_add_right (a.trans m)
  have c : (∑ x ∈ W, d x)^2 ≤ W.card * ∑ x ∈ W, d x^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) W (fun _ => 1) d
  have n : (∑ x ∈ W, d x^2) ≤ t :=
    (sum_le_sum_of_subset (filter_subset _ _)).trans b
  exact (Nat.pow_le_pow_left l 2).trans (c.trans (Nat.mul_le_mul_left _ n))

end Xinghan.Pedigree
