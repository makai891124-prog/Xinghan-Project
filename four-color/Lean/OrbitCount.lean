import Std

/-!
# 由可观测相位推得有限状态数的整除性

相位前进一格时，本格的每个状态进入下一格。单射保证各格大小不会下降，
而最后一格又回到第一格，所以各格必等大。证明不要求状态本身恰好走一圈。
-/

namespace Xinghan.OrbitCount

variable {X Y V : Type} {k : Nat} {l : List X}

def Finite (X : Type) : Prop :=
  ∃ l : List X, l.Nodup ∧ ∀ x, x ∈ l

/-- 任何不合并状态的映射给出长度不等式。 -/
theorem size_le {xs : List X} {ys : List Y} (nx : xs.Nodup)
    (f : X → Y) (hf : ∀ x y, f x = f y → x = y)
    (lands : ∀ x ∈ xs, f x ∈ ys) : xs.length ≤ ys.length := by
  have nd : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply nx.imp
    intro x y ne eq
    exact ne (hf x y eq)
  have sub : xs.map f ⊆ ys := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact lands x hx
  simpa only [List.length_map] using nd.length_le_of_subset sub

theorem equal_size {xs : List X} {ys : List Y}
    (nx : xs.Nodup) (ax : ∀ x, x ∈ xs) (ny : ys.Nodup) (ay : ∀ y, y ∈ ys)
    (f : X → Y) (g : Y → X) (hf : ∀ x y, f x = f y → x = y)
    (hg : ∀ x y, g x = g y → x = y) : xs.length = ys.length :=
  Nat.le_antisymm (size_le nx f hf (fun x _ => ay (f x)))
    (size_le ny g hg (fun y _ => ax (g y)))

def fiber (phase : X → Nat) (l : List X) (i : Nat) : List X :=
  l.filter (fun x => decide (phase x = i))

def below (phase : X → Nat) (l : List X) (i : Nat) : List X :=
  l.filter (fun x => decide (phase x < i))

theorem mem_fiber {phase : X → Nat} {x : X} {i : Nat} :
    x ∈ fiber phase l i ↔ x ∈ l ∧ phase x = i := by simp [fiber]

theorem below_next (phase : X → Nat) (l : List X) (i : Nat) :
    (below phase l (i+1)).length = (below phase l i).length +
      (fiber phase l i).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold below fiber at *
    by_cases e : phase x = i
    · simp [e,ih,Nat.add_assoc]
    · by_cases lt : phase x < i
      · have h : phase x < i+1 := by omega
        simp [e,lt,h,ih]
        omega
      · have h : ¬ phase x < i+1 := by omega
        simp [e,lt,h,ih]

/-- 只用到相位能循环和状态不丢失。 -/
theorem cyclic_sizes (n : Nat → Nat) (hk : 0 < k)
    (up : ∀ i, i < k → n i ≤ n ((i+1) % k)) (i : Nat) (hi : i < k) :
    n i = n 0 := by
  have mono : ∀ a b, a ≤ b → b < k → n a ≤ n b := by
    intro a b
    induction b with
    | zero =>
      intro le _
      have eq : a = 0 := by omega
      simp [eq]
    | succ b ih =>
      intro le lt
      by_cases e : a = b+1
      · simp [e]
      have inc := up b (by omega)
      rw [Nat.mod_eq_of_lt lt] at inc
      exact Nat.le_trans (ih (by omega) (by omega)) inc
  have last := up (k-1) (by omega)
  rw [Nat.sub_add_cancel hk, Nat.mod_self] at last
  exact Nat.le_antisymm (Nat.le_trans (mono i (k-1) (by omega) (by omega)) last)
    (mono 0 i (Nat.zero_le _) hi)

theorem cycle_equal (hk : 0 < k) (nd : l.Nodup) (all : ∀ x, x ∈ l)
    (step : X → X) (inj : ∀ x y, step x = step y → x = y)
    (phase : X → Nat) (_lt : ∀ x, phase x < k)
    (advance : ∀ x, phase (step x) = (phase x + 1) % k)
    (i : Nat) (hi : i < k) :
    (fiber phase l i).length = (fiber phase l 0).length := by
  apply cyclic_sizes (fun j => (fiber phase l j).length) hk _ i hi
  intro j _
  have uniq : (fiber phase l j).Nodup := nd.filter _
  refine size_le uniq step inj ?_
  intro x hx
  exact mem_fiber.mpr ⟨all _, by rw [advance, (mem_fiber.mp hx).2]⟩

theorem cycle_count (hk : 0 < k) (nd : l.Nodup) (all : ∀ x, x ∈ l)
    (step : X → X) (inj : ∀ x y, step x = step y → x = y)
    (phase : X → Nat) (lt : ∀ x, phase x < k)
    (advance : ∀ x, phase (step x) = (phase x + 1) % k) :
    l.length = k * (fiber phase l 0).length := by
  have eq := cycle_equal hk nd all step inj phase lt advance
  have part : ∀ j ≤ k, (below phase l j).length = j * (fiber phase l 0).length := by
    intro j
    induction j with
    | zero =>
      intro _
      have empty : below phase l 0 = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        simp [below]
      rw [empty, Nat.zero_mul]
      rfl
    | succ j ih =>
      intro le
      rw [below_next, ih (by omega), eq j le, Nat.succ_mul]
  have full : below phase l k = l := List.filter_eq_self.mpr
    (fun x _ => decide_eq_true (lt x))
  exact (congrArg List.length full.symm).trans (part k (Nat.le_refl _))

theorem cycle_dvd (hk : 0 < k) (nd : l.Nodup) (all : ∀ x, x ∈ l)
    (step : X → X) (inj : ∀ x y, step x = step y → x = y)
    (phase : X → Nat) (lt : ∀ x, phase x < k)
    (advance : ∀ x, phase (step x) = (phase x + 1) % k) :
    k ∣ l.length :=
  ⟨_, cycle_count hk nd all step inj phase lt advance⟩

/-! ## 只证明存在有限清单，不实际生成图的着色 -/

theorem unique_cover (s : List X) : ∃ t : List X, t.Nodup ∧ s ⊆ t := by
  induction s with
  | nil => exact ⟨[],by simp,fun _ h => h⟩
  | cons x xs ih =>
    obtain ⟨t,nd,inc⟩ := ih
    by_cases h : x ∈ t
    · refine ⟨t,nd,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | e
      · exact h
      · exact inc e
    · refine ⟨x :: t, List.nodup_cons.mpr ⟨h,nd⟩, ?_⟩
      intro z hz
      exact List.mem_cons.mpr ((List.mem_cons.mp hz).imp_right (fun e => inc e))

/-- 对有限多个可能读数分别给出有限性，就能合并成一次有限性证明。 -/
theorem finite_parts (read : X → Y) (values : List Y) (cover : ∀ x, read x ∈ values)
    (part : ∀ y, Finite {x : X // read x = y}) : Finite X := by
  let block := fun y => (Classical.choose (part y)).map Subtype.val
  obtain ⟨t,nd,inc⟩ := unique_cover (values.flatMap block)
  refine ⟨t,nd,?_⟩
  intro x
  apply inc
  refine List.mem_flatMap.mpr ⟨read x,cover x,?_⟩
  exact List.mem_map.mpr ⟨⟨x,rfl⟩,(Classical.choose_spec (part _)).2 _,rfl⟩

/-- 若有限表上的两位读数唯一确定整个状态，便存在全体状态的无重复清单。
    状态类型本身可以带任意约束，支撑表也可以有重复。 -/
theorem finite_of_determined (s : List V) (read : X → V → Bool × Bool)
    (sep : ∀ x y, (∀ v ∈ s, read x v = read y v) → x = y) : Finite X := by
  induction s generalizing X with
  | nil =>
    by_cases h : Nonempty X
    · obtain ⟨x⟩ := h
      exact ⟨[x],by simp,fun y => List.mem_singleton.mpr (sep y x (by simp))⟩
    · exact ⟨[],by simp,fun y => (h ⟨y⟩).elim⟩
  | cons v s ih =>
    refine finite_parts (fun x => read x v)
      [(false,false), (false,true), (true,false), (true,true)] ?_ ?_
    · intro x
      obtain ⟨a,b⟩ := read x v
      cases a <;> cases b <;> simp
    · intro value
      refine ih (fun x w => read x.val w) ?_
      intro x y same
      apply Subtype.ext
      apply sep
      intro w hw
      rcases List.mem_cons.mp hw with rfl | e
      · exact x.property.trans y.property.symm
      · exact same w e

/-- 只在支撑表中自由选择颜色，其余名字按给定规则固定，最后施加任意谓词。 -/
theorem finite_supported (s : List V) (outside : V → Bool × Bool)
    (P : (V → Bool × Bool) → Prop) :
    Finite {c : V → Bool × Bool // P c ∧ ∀ v, v ∉ s → c v = outside v} := by
  refine finite_of_determined s (fun x => x.val) ?_
  intro x y same
  apply Subtype.ext
  funext v
  by_cases h : v ∈ s
  · exact same v h
  · exact (x.property.2 v h).trans (y.property.2 v h).symm

/-- 也可以把支撑表成员直接作为函数定义域。 -/
theorem finite_on (s : List V) (P : ({v : V // v ∈ s} → Bool × Bool) → Prop) :
    Finite {c : {v : V // v ∈ s} → Bool × Bool // P c} := by
  classical
  refine finite_of_determined s
    (fun x v => if h : v ∈ s then x.val ⟨v,h⟩ else (false,false)) ?_
  intro x y same
  apply Subtype.ext
  funext v
  simpa [v.property] using same v.val v.property

end Xinghan.OrbitCount
