import FifteenPathHeavy

/-!
任意 e 次错报的预排上界。沿整段从参照出发再回到参照，重复 e 遍，另把每个位置单问一次。连同触及区间的下界得到精确问数。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

variable {e : Nat}

def checkAll : Nat → List Link
  | 0 => []
  | m+1 => (0,m+1)::checkAll m

theorem checkAll_length (m : Nat) : (checkAll m).length=m := by
  induction m <;> simp [checkAll, *]

theorem checkAll_one (w : Word n) {j m}
    (h : j≤m) (v : wire w j=true) : 1≤hits w (checkAll m) := by
  induction m with
  | zero => simp [show j=0 by omega,wire_zero] at v
  | succ m ih =>
    rw [checkAll,hits]
    by_cases a : j=m+1
    · subst j;simp [ask,wire_zero,v]
    have r := ih (by omega)
    omega

def fixedPlan (n e : Nat) := copies (cycle n) e ++ checkAll n

theorem length (n e : Nat) : (fixedPlan n e).length=n*(e+1)+e := by
  rw [fixedPlan,List.length_append,copies_len,cycle,run_length,checkAll_length,
    Nat.add_mul,Nat.one_mul,Nat.mul_succ];omega

theorem line_join {a b} (h : line a) (k : line b) : line (a++b) := by
  intro q y
  rcases List.mem_append.mp y with g|g
  · exact h _ g
  exact k _ g

theorem line_plan (n e : Nat) : line (fixedPlan n e) := by
  have r (j i) : line (run i j) := by
    induction j generalizing i with
    | zero => simp [line,run]
    | succ j ih =>
      intro q h
      rw [run] at h
      rcases List.mem_cons.mp h with g|g
      · subst q;exact Or.inr rfl
      exact ih _ _ g
  have a (m) : line (checkAll m) := by
    induction m with
    | zero => simp [checkAll,line]
    | succ m ih =>
      intro q h
      rw [checkAll] at h
      rcases List.mem_cons.mp h with g|g
      · subst q;exact Or.inl rfl
      exact ih _ g
  apply line_join _ (a n)
  induction e with
  | zero => simp [copies,line]
  | succ e ih => exact line_join (r _ 0) ih

theorem succeed : unique_read n e (fixedPlan n e) := by
  rw [distance_iff]
  intro w h
  obtain ⟨j,u,v⟩ := exists_high h
  rw [fixedPlan,hits_append,many]
  exact Nat.add_le_add (Nat.mul_le_mul_right e (twice h)) (checkAll_one w u v)

theorem fixed_exact (u : 0<n) (e t : Nat) :
    (∃ s, line s ∧ unique_read n e s ∧ s.length≤t) ↔ n*(e+1)+e≤t := by
  constructor
  · rintro ⟨s,p,h,r⟩
    exact Nat.le_trans (lower u p h) r
  intro m
  exact ⟨fixedPlan n e,line_plan n e,succeed,by rwa [length]⟩

end Xinghan.Marked.Contact.Span.Echo.Local
