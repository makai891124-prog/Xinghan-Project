import Sieve

/-!
# 一条路径不连续生效时，一个周期需要多少条路径

时刻取 0 到 p−1，另用第 p 刻的读数与第 0 刻相同来闭合。
这里只要求事件在首尾同答，不要求状态本身或未来的轨道相同。
-/

namespace Xinghan.Sieve

variable {R : Type}

theorem count_append {X : Type} (u v : List X) (P : X → Prop) :
    count (u ++ v) P = count u P + count v P := by simp [count,restrictTo]

theorem count_shift (A : Nat → Prop) (p : Nat) (back : A p ↔ A 0) :
    count (List.range p) (fun i => A (i+1)) = count (List.range p) A := by
  have h : count (List.range p ++ [p]) A =
      count ([0] ++ (List.range p).map Nat.succ) A := by
    rw [← List.range_succ]
    exact congrArg (fun u => count u A) List.range_succ_eq_map
  have same : count [p] A = count [0] A := by
    by_cases a : A p
    · exact (count_all (u := [p]) (P := A) (by simp [a])).trans
        (count_all (u := [0]) (P := A) (by simp [back.mp a])).symm
    · have b := mt back.mpr a
      exact (count_none (u := [p]) (P := A) (by simp [a])).trans
        (count_none (u := [0]) (P := A) (by simp [b])).symm
  have mapped : count ((List.range p).map Nat.succ) A =
      count (List.range p) (fun i => A (i+1)) := by
    unfold count restrictTo
    rw [List.filter_map,List.length_map]
    rfl
  rw [count_append,count_append,same,mapped] at h
  omega

/-- 生效时刻与它的单步平移不相交，且闭合保证两者等多。 -/
theorem isolated_count (A : Nat → Prop) (p : Nat) (back : A p ↔ A 0)
    (apart : ∀ i, i < p → A i → ¬ A (i+1)) :
    2 * count (List.range p) A ≤ p := by
  have eq := count_union (List.range p) A (fun i => A (i+1))
  have empty : count (List.range p) (fun i => A i ∧ A (i+1)) = 0 :=
    count_none (fun i hi h => apart i (List.mem_range.mp hi) h.1 h.2)
  rw [count_restrict,empty,count_shift A p back] at eq
  have bound := count_le (List.range p) (fun i => A i ∨ A (i+1))
  rw [List.length_range] at bound
  omega

theorem first_cap (p : Nat) (rs : List R) (active : R → Nat → Prop)
    (back : ∀ r ∈ rs, active r p ↔ active r 0)
    (apart : ∀ r ∈ rs, ∀ i, i < p → active r i → ¬ active r (i+1)) :
    first (List.range p) rs active ≤ rs.length * (p/2) := by
  induction rs with
  | nil => simp [first]
  | cons r rs ih =>
    have tail := ih (fun t ht => back t (List.mem_cons_of_mem _ ht))
      (fun t ht => apart t (List.mem_cons_of_mem _ ht))
    have head := isolated_count (active r) p (back r List.mem_cons_self)
      (apart r List.mem_cons_self)
    rw [first_cons,List.length_cons,Nat.succ_mul]
    omega

/-- 路径可按任何标签索引。若索引重复，先去重会得到更强的界。 -/
theorem period_bound (p : Nat) (rs : List R) (active : R → Nat → Prop)
    (cover : ∀ i, i < p → ∃ r ∈ rs, active r i)
    (back : ∀ r ∈ rs, active r p ↔ active r 0)
    (apart : ∀ r ∈ rs, ∀ i, i < p → active r i → ¬ active r (i+1)) :
    p ≤ rs.length * (p/2) := by
  have cap := Nat.le_trans (union_bound (List.range p) rs active)
    (first_cap p rs active back apart)
  rw [count_all (P := hit rs active) (fun i hi => cover i (List.mem_range.mp hi)),
    List.length_range] at cap
  exact cap

theorem two_needed (p : Nat) (rs : List R) (active : R → Nat → Prop)
    (cover : ∀ i, i < p → ∃ r ∈ rs, active r i)
    (back : ∀ r ∈ rs, active r p ↔ active r 0)
    (apart : ∀ r ∈ rs, ∀ i, i < p → active r i → ¬ active r (i+1))
    (pos : 0 < p) : 2 ≤ rs.length := by
  have cap := period_bound p rs active cover back apart
  apply Classical.byContradiction
  intro few
  have h := Nat.mul_le_mul_right (p/2) (show rs.length ≤ 1 by omega)
  omega

theorem three_if_odd (p : Nat) (rs : List R) (active : R → Nat → Prop)
    (cover : ∀ i, i < p → ∃ r ∈ rs, active r i)
    (back : ∀ r ∈ rs, active r p ↔ active r 0)
    (apart : ∀ r ∈ rs, ∀ i, i < p → active r i → ¬ active r (i+1))
    (odd : p % 2 = 1) : 3 ≤ rs.length := by
  have cap := period_bound p rs active cover back apart
  apply Classical.byContradiction
  intro few
  have h := Nat.mul_le_mul_right (p/2) (show rs.length ≤ 2 by omega)
  omega

/-- 即使同一标签出现多次，正周期也需要两个不同标签实际生效。 -/
theorem distinct_two_needed (p : Nat) (rs : List R) (active : R → Nat → Prop)
    (cover : ∀ i, i < p → ∃ r ∈ rs, active r i)
    (back : ∀ r ∈ rs, active r p ↔ active r 0)
    (apart : ∀ r ∈ rs, ∀ i, i < p → active r i → ¬ active r (i+1))
    (pos : 0 < p) :
    ∃ a ∈ rs, ∃ b ∈ rs, a ≠ b ∧ active a 0 ∧ active b 1 ∧ 1 < p := by
  obtain ⟨a,ha,now⟩ := cover 0 pos
  have off := apart a ha 0 pos now
  change ¬ active a 1 at off
  have later : 1 < p := by
    by_cases h : p = 1
    · exact False.elim (off (h ▸ (back a ha).mpr now))
    · omega
  obtain ⟨b,hb,next⟩ := cover 1 later
  exact ⟨a,ha,b,hb,fun e => off (e ▸ next),now,next,later⟩

/-- 两条路径若已足够，周期必偶。每刻恰一条生效，下一刻换到另一条。 -/
theorem two_alternate (p : Nat) (A B : Nat → Prop)
    (cover : ∀ i, i < p → A i ∨ B i)
    (backA : A p ↔ A 0) (backB : B p ↔ B 0)
    (apartA : ∀ i, i < p → A i → ¬ A (i+1))
    (apartB : ∀ i, i < p → B i → ¬ B (i+1)) :
    p % 2 = 0 ∧ count (List.range p) A = p/2 ∧ count (List.range p) B = p/2 ∧
      ∀ i, i < p → (A i ↔ ¬ B i) ∧ (A (i+1) ↔ B i) ∧ (B (i+1) ↔ A i) := by
  have capA := isolated_count A p backA apartA
  have capB := isolated_count B p backB apartB
  have total := count_union (List.range p) A B
  have fill : count (List.range p) (fun i => A i ∨ B i) = (List.range p).length :=
    count_all (fun i hi => cover i (List.mem_range.mp hi))
  rw [fill,List.length_range] at total
  refine ⟨by omega,by omega,by omega,?_⟩
  intro i hi
  have now := cover i hi
  have next : A (i+1) ∨ B (i+1) := by
    by_cases last : i+1 = p
    · rw [last,backA,backB]
      exact cover 0 (by omega)
    · exact cover _ (by omega)
  have a := apartA i hi
  have b := apartB i hi
  exact ⟨⟨fun ai bi => next.elim (a ai) (b bi), fun nb => now.resolve_right nb⟩,
    ⟨fun an => now.resolve_left (fun ai => a ai an),fun bi => next.resolve_right (b bi)⟩,
    ⟨fun bn => now.resolve_right (fun bi => b bi bn),fun ai => next.resolve_left (a ai)⟩⟩

/-- 奇周期中，除第零、第一刻选出的两个不同标签外，必有一刻二者均不生效。 -/
theorem distinct_three_if_odd (p : Nat) (rs : List R) (active : R → Nat → Prop)
    (cover : ∀ i, i < p → ∃ r ∈ rs, active r i)
    (back : ∀ r ∈ rs, active r p ↔ active r 0)
    (apart : ∀ r ∈ rs, ∀ i, i < p → active r i → ¬ active r (i+1))
    (odd : p % 2 = 1) :
    ∃ a ∈ rs, ∃ b ∈ rs, ∃ c ∈ rs, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      active a 0 ∧ active b 1 ∧ ∃ i < p, ¬ active a i ∧ ¬ active b i ∧ active c i := by
  obtain ⟨a,ha,b,hb,ab,now,next,_⟩ :=
    distinct_two_needed p rs active cover back apart (by omega)
  have gap : ∃ i < p, ¬ active a i ∧ ¬ active b i := by
    apply Classical.byContradiction
    intro no
    have both : ∀ i, i < p → active a i ∨ active b i := by
      intro i hi
      by_cases h : active a i
      · exact .inl h
      · exact .inr (Classical.byContradiction fun f => no ⟨i,hi,h,f⟩)
    have even := (two_alternate p _ _ both (back a ha) (back b hb)
      (apart a ha) (apart b hb)).1
    omega
  obtain ⟨i,hi,offA,offB⟩ := gap
  obtain ⟨c,hc,onC⟩ := cover i hi
  exact ⟨a,ha,b,hb,c,hc,ab,fun e => offA (e ▸ onC),fun e => offB (e ▸ onC),
    now,next,i,hi,offA,offB,onC⟩

end Xinghan.Sieve
