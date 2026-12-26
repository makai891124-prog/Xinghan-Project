import ReturnOrder

/-!
# 同一个异步闭集内的负闭路

一次更新只将一个活跃位写成它当前的输出。非自环只记录这种更新
把另一个原本稳定的位变成活跃位的场合。自环记录更新后立即要求翻回。

给定任意冻结切片，可以从任一起点进入某个更新闭合且内部互达的集合。
若闭集没有共同不动点，其中一定出现一条由上述激活关系组成的负闭路。
-/

namespace Xinghan.CoherentTrap

open Classical
open Xinghan.ReturnOrder (Frozen set set_at set_off)

variable {I X : Type} {L : List I} {F : (I → Bool) → I → Bool}
  {a x y z : I → Bool} {i j : I} {b d : Bool} {T U : (I → Bool) → Prop}

noncomputable abbrev fire (F : (I → Bool) → I → Bool) (x : I → Bool) (i : I) :=
  set i (F x i) x

def Edge (L : List I) (F : (I → Bool) → I → Bool) (T : (I → Bool) → Prop)
    (i : I) (b : Bool) (j : I) (d : Bool) : Prop :=
  i ∈ L ∧ j ∈ L ∧ ∃ x, T x ∧ T (fire F x i) ∧ x i = b ∧ x i ≠ F x i ∧
    F x j = d ∧ F x j ≠ F (fire F x i) j ∧ (i = j ∨ x j = F x j)

inductive Walk (L : List I) (F : (I → Bool) → I → Bool) (T : (I → Bool) → Prop) :
    I → Bool → I → Bool → Prop where
  | edge {i j : I} {b d : Bool} : Edge L F T i b j d → Walk L F T i b j d
  | join {i j k : I} {b d e : Bool} : Walk L F T i b j d →
      Walk L F T j d k e → Walk L F T i b k e

theorem Edge.influence (fr : ∀ x, T x → Frozen L a x) (h : Edge L F T i b j d) :
    ReturnOrder.Influence L F a i b j d := by
  obtain ⟨mi,mj,s,hx,hy,rfl,ne,rfl,diff,_⟩ := h
  exact ⟨mi,mj,s,fire F s i,fr s hx,fr _ hy,fun k nk => (set_off _ _ nk).symm,
    rfl,by rwa [fire,set_at],rfl,diff⟩

theorem Walk.project (fr : ∀ x, T x → Frozen L a x) (h : Walk L F T i b j d) :
    ReturnOrder.Walk L F a i b j d := by
  induction h with
  | edge e => exact .edge (e.influence fr)
  | join _ _ left right => exact .join left right

theorem Walk.enlarge (sub : ∀ x, U x → T x) (h : Walk L F U i b j d) :
    Walk L F T i b j d := by
  induction h with
  | edge e =>
    obtain ⟨mi,mj,s,hs,ht,rest⟩ := e
    exact .edge ⟨mi,mj,s,sub _ hs,sub _ ht,rest⟩
  | join _ _ left right => exact .join left right

/-- 实际的异步更新，允许起点等于终点的零步路径。 -/
inductive Reach (L : List I) (F : (I → Bool) → I → Bool) (x : I → Bool) :
    (I → Bool) → Prop where
  | refl : Reach L F x x
  | step {y : I → Bool} {i : I} : Reach L F x y → i ∈ L → y i ≠ F y i →
      Reach L F x (fire F y i)

theorem Reach.trans (h : Reach L F x y) (g : Reach L F y z) : Reach L F x z := by
  induction g with
  | refl => exact h
  | step _ m ne ih => exact ih.step m ne

theorem Reach.closed (closed : ∀ s, T s → ∀ k ∈ L, T (fire F s k))
    (hx : T x) (h : Reach L F x y) : T y := by
  induction h with
  | refl => exact hx
  | step _ m _ ih => exact closed _ ih _ m

theorem Reach.update (h : Reach L F x y) (m : i ∈ L) : Reach L F x (fire F y i) := by
  by_cases e : y i = F y i
  · have eq : fire F y i = y := by
      funext j
      by_cases ji : j = i
      · subst j
        exact (set_at _ _ _).trans e.symm
      · exact set_off _ _ ji
    rwa [eq]
  · exact h.step m e

theorem Reach.frozen (hx : Frozen L a x) (h : Reach L F x y) : Frozen L a y := by
  apply h.closed _ hx
  intro s hs k m j off
  have ne : j ≠ k := fun e => off (e.symm ▸ m)
  exact (set_off _ _ ne).trans (hs j off)

theorem minimize (p : X → Prop) (w : X → Nat) (nonempty : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, p y → w x ≤ w y := by
  obtain ⟨x,hx⟩ := nonempty
  suffices aux : ∀ n, ∀ s, p s → w s = n → ∃ x, p x ∧ ∀ y, p y → w x ≤ w y from
    aux _ _ hx rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hs eq
    by_cases h : ∃ t, p t ∧ w t < n
    · obtain ⟨t,ht,lt⟩ := h
      exact ih _ lt _ ht rfl
    · exact ⟨s,hs,fun t ht => Nat.le_of_not_gt fun e => h ⟨t,ht,eq ▸ e⟩⟩

noncomputable def mass (xs : List X) (p : X → Prop) :=
  (xs.filter (fun s => decide (p s))).length

theorem mass_cons (x : X) (xs : List X) (p : X → Prop) :
    mass (x :: xs) p = mass xs p + (if p x then 1 else 0) := by
  by_cases h : p x <;> simp [mass,h]

theorem mass_mono {p q : X → Prop} (sub : ∀ t, p t → q t) (xs : List X) :
    mass xs p ≤ mass xs q := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons s xs ih =>
    rw [mass_cons,mass_cons]
    by_cases hs : p s
    · simp [hs,sub _ hs,ih]
    · simp [hs]; omega

theorem mass_lt {p q : X → Prop} (sub : ∀ t, p t → q t) {s : X} {xs : List X}
    (ms : s ∈ xs) (yes : q s) (no : ¬ p s) : mass xs p < mass xs q := by
  induction xs with
  | nil => contradiction
  | cons t xs ih =>
    rw [mass_cons,mass_cons]
    rcases List.mem_cons.mp ms with rfl|m
    · have le := mass_mono sub xs
      simp [yes,no]
      omega
    · have lt := ih m
      by_cases ht : p t
      · simp [ht,sub _ ht,lt]
      · simp [ht]; omega

/-- 这张表只用于证明冻结切片有限。 -/
noncomputable def states (a : I → Bool) : List I → List (I → Bool)
  | [] => [a]
  | i :: L => (states a L).map (set i false) ++ (states a L).map (set i true)

theorem in_states (h : Frozen L a x) : x ∈ states a L := by
  induction L generalizing x with
  | nil =>
    have e : x = a := funext (fun s => h s (by simp))
    simp [states,e]
  | cons i L ih =>
    let y := set i (a i) x
    have fy : Frozen L a y := by
      intro k off
      by_cases ne : k = i
      · subst k
        exact set_at _ _ _
      · exact (set_off _ _ ne).trans (h _ (by simp [ne,off]))
    have eq : set i (x i) y = x := by
      funext j
      by_cases e : j = i
      · subst j
        exact set_at _ _ _
      · exact (set_off _ _ e).trans (set_off _ _ e)
    rw [states,List.mem_append]
    cases hx : x i with
    | false => exact .inl (List.mem_map.mpr ⟨y,ih fy,by rwa [hx] at eq⟩)
    | true => exact .inr (List.mem_map.mpr ⟨y,ih fy,by rwa [hx] at eq⟩)

/-- 从起点可达的状态中，选一个可达集合极小者。 -/
theorem terminal (L : List I) (F : (I → Bool) → I → Bool) (a x : I → Bool)
    (hx : Frozen L a x) :
    ∃ T : (I → Bool) → Prop, (∃ y, T y) ∧ (∀ y, T y → Frozen L a y) ∧
      (∀ y, T y → ∀ i ∈ L, T (fire F y i)) ∧ (∀ y, T y → Reach L F x y) ∧
      ∀ y, T y → ∀ z, T z → Reach L F y z := by
  let w := fun y => mass (states a L) (Reach L F y)
  obtain ⟨s,hs,small⟩ := minimize (Reach L F x) w ⟨x,.refl⟩
  exact ⟨Reach L F s,⟨s,.refl⟩,fun _ g => (hs.trans g).frozen hx,fun _ g _ m => g.update m,
    fun _ g => hs.trans g,fun y hy z hz => byContradiction fun no =>
      Nat.not_lt_of_ge (small y (hs.trans hy))
        (mass_lt (fun _ k => hy.trans k) (in_states ((hs.trans hz).frozen hx)) hz no)⟩


/-- 记录活跃位及它更新前的值。 -/
def Active (L : List I) (F : (I → Bool) → I → Bool) (T : (I → Bool) → Prop)
    (p : I × Bool) : Prop :=
  p.1 ∈ L ∧ ∃ x, T x ∧ x p.1 = p.2 ∧ x p.1 ≠ F x p.1

def Anc (L : List I) (F : (I → Bool) → I → Bool) (T : (I → Bool) → Prop)
    (q p : I × Bool) : Prop :=
  Active L F T p ∧ (p = q ∨ Walk L F T p.1 p.2 q.1 q.2)

def events (L : List I) := L.map (fun i => (i,false)) ++ L.map (fun i => (i,true))

theorem in_events {p : I × Bool} (m : p.1 ∈ L) : p ∈ events L := by
  rcases p with ⟨s,b⟩
  rw [events,List.mem_append]
  cases b
  · exact .inl (List.mem_map.mpr ⟨s,m,rfl⟩)
  · exact .inr (List.mem_map.mpr ⟨s,m,rfl⟩)

theorem Anc.trans {p q r : I × Bool} (h : Anc L F T r q) (g : Anc L F T q p) :
    Anc L F T r p := by
  rcases h.2 with e|h
  · exact e ▸ g
  rcases g.2 with e|k
  · subst p
    exact ⟨g.1,.inr h⟩
  · exact ⟨g.1,.inr (.join k h)⟩

theorem Active.anc {p : I × Bool} (h : Active L F T p) : Anc L F T p p :=
  ⟨h,.inl rfl⟩

/-- 取祖先数最少的活跃事件。其祖先全都能从它返回，所以无负闭路
    就保证这批事件中每个位只出现一个方向。 -/
theorem source_group (nonempty : ∃ p, Active L F T p)
    (no : ¬ ∃ i ∈ L, ∃ b, Walk L F T i b i (!b)) :
    ∃ D : I × Bool → Prop,
      (∃ p, D p ∧ Active L F T p) ∧
      (∀ p q, D q → Anc L F T q p → D p) ∧
      ∀ i b d, D (i,b) → D (i,d) → b = d := by
  obtain ⟨s,hs,small⟩ := minimize (Active L F T)
      (fun q => mass (events L) (Anc L F T q)) nonempty
  have rev (p) (h : Anc L F T s p) : Anc L F T p s := by
    apply byContradiction
    intro ne
    exact Nat.not_lt_of_ge (small p h.1)
      (mass_lt (fun _ g => h.trans g) (in_events hs.1) hs.anc ne)
  refine ⟨Anc L F T s,⟨s,hs.anc,hs⟩,fun _ _ h e => h.trans e,?_⟩
  intro j m n left right
  rcases ((rev _ right).trans left).2 with eq|path
  · exact congrArg Prod.snd eq
  · apply byContradiction
    intro ne
    have flip : n = !m := by cases m <;> cases n <;> simp_all
    exact no ⟨j,left.1.1,m,flip ▸ path⟩

def Quiet (L : List I) (F : (I → Bool) → I → Bool) (D : I × Bool → Prop)
    (x : I → Bool) := ∀ i ∈ L, D (i,x i) → x i = F x i

theorem quiet_some {D : I × Bool → Prop} (init : ∃ x, T x)
    (closed : ∀ x, T x → ∀ i ∈ L, T (fire F x i))
    (consistent : ∀ i b d, D (i,b) → D (i,d) → b = d) :
    ∃ x, T x ∧ Quiet L F D x := by
  let w := fun x : I → Bool => mass L (fun i => D (i,x i))
  obtain ⟨s,hs,small⟩ := minimize T w init
  refine ⟨s,hs,?_⟩
  intro k m h
  apply byContradiction
  intro ne
  have atK : fire F s k k = F s k := set_at _ _ _
  have sub (i) (e : D (i,fire F s k i)) : D (i,s i) := by
    by_cases ik : i = k
    · rw [ik]; exact h
    · rwa [fire,set_off _ _ ik] at e
  exact Nat.not_lt_of_ge (small _ (closed s hs k m))
    (mass_lt sub m h (fun e => ne ((consistent _ _ _ h e).trans atK)))


/-- 祖先闭合的事件群一旦全部静止，其他位的更新也无法重新激活它。
    若发火位本身变成反向活跃，则对应一条负自环。 -/
theorem quiet_closed {D : I × Bool → Prop} (hs : T x) (ht : T (fire F x i))
    (m : i ∈ L) (ne : x i ≠ F x i)
    (up : ∀ p q, D q → Anc L F T q p → D p)
    (quiet : Quiet L F D x) : Quiet L F D (fire F x i) := by
  intro j mj inD
  have before : i = j ∨ x j = F x j := by
    by_cases e : j = i
    · exact .inl e.symm
    · have eq : fire F x i j = x j := set_off _ _ e
      exact .inr (quiet j mj (eq ▸ inD))
  have hit : F x j = fire F x i j := by
    rcases before with e|eq
    · subst j
      exact (set_at _ _ _).symm
    · by_cases e : j = i
      · subst j
        exact (set_at _ _ _).symm
      · exact eq.symm.trans (set_off _ _ e).symm
  apply byContradiction
  intro changed
  have arc : Edge L F T i (x i) j (fire F x i j) :=
    ⟨m,mj,x,hs,ht,rfl,ne,hit,fun h => changed (hit.symm.trans h),before⟩
  have old : D (i,x i) := up _ _ inD
    ⟨⟨m,x,hs,rfl,ne⟩,.inr (.edge arc)⟩
  exact ne (quiet _ m old)

/-- 在同一互达闭集中选取负闭路。每条边都表示一次实际异步激活。 -/
theorem terminal_negative (L : List I) (F : (I → Bool) → I → Bool)
    (T : (I → Bool) → Prop) (init : ∃ x, T x)
    (closed : ∀ x, T x → ∀ i ∈ L, T (fire F x i))
    (mutualReach : ∀ y, T y → ∀ z, T z → Reach L F y z)
    (miss : ∀ x, T x → ¬ ∀ i ∈ L, F x i = x i) :
    ∃ i ∈ L, ∃ b, Walk L F T i b i (!b) := by
  apply byContradiction
  intro no
  have active : ∃ p, Active L F T p := by
    obtain ⟨s,hs⟩ := init
    apply byContradiction
    intro none
    exact miss _ hs (fun i m => Eq.symm (byContradiction fun ne =>
      none ⟨(i,s i),m,s,hs,rfl,ne⟩))
  obtain ⟨D,⟨⟨i,b⟩,di,mi,s,hs,hb,ne⟩,up,consistent⟩ := source_group active no
  obtain ⟨t,ht,quiet⟩ := quiet_some init closed consistent
  have all (y) (h : Reach L F t y) : Quiet L F D y := by
    induction h with
    | refl => exact quiet
    | step prev m changed ih =>
      have old := prev.closed closed ht
      exact quiet_closed old (closed _ old _ m) m changed up ih
  have eq : s i = b := hb
  exact ne (all s (mutualReach t ht s hs) i mi (eq.symm ▸ di))

theorem negative (L : List I) (F : (I → Bool) → I → Bool) (a : I → Bool)
    (T : (I → Bool) → Prop) (init : ∃ x, T x)
    (fr : ∀ x, T x → Frozen L a x)
    (closed : ∀ x, T x → ∀ i ∈ L, T (fire F x i))
    (miss : ∀ x, T x → ¬ ∀ i ∈ L, F x i = x i) :
    ∃ i ∈ L, ∃ b, Walk L F T i b i (!b) := by
  obtain ⟨s,hs⟩ := init
  obtain ⟨U,nonempty,_,stable,arrive,together⟩ := terminal L F a s (fr s hs)
  have sub : ∀ x, U x → T x := fun x h => (arrive _ h).closed closed hs
  obtain ⟨i,m,b,path⟩ := terminal_negative L F U nonempty stable together
    (fun y hy => miss y (sub y hy))
  exact ⟨i,m,b,path.enlarge sub⟩

end Xinghan.CoherentTrap
