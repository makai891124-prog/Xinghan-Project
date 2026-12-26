import Std

/-!
# 四色拼接究竟要记住什么

两个子图的颜色名称可以各自重排。它们能相接的条件是公共顶点上
“哪两点同色”的关系一致。边界大小不限。最后一节允许添加新顶点，
证明对任意图环境而言，这些相等关系组成的集合恰好刻画可替换性。
用于区分两种历史的测试图未必平面。
-/

namespace Xinghan.Boundary

abbrev Color := Bool × Bool

variable {V A : Type}

/-- 只记录同色关系，不记录颜色名称。 -/
def Pattern (B : V → Prop) (c d : V → A) : Prop :=
  ∀ x y, B x → B y → (c x = c y ↔ d x = d y)

structure Renaming (A : Type) where
  f : A → A
  undo : A → A
  leftInv : ∀ a, undo (f a) = a
  rightInv : ∀ a, f (undo a) = a

theorem Renaming.inj (p : Renaming A) {a b : A} (h : p.f a = p.f b) : a = b :=
  (p.leftInv a).symm.trans ((congrArg p.undo h).trans (p.leftInv b))

def Renaming.identity (A : Type) : Renaming A :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def Renaming.thenDo (p q : Renaming A) : Renaming A where
  f a := q.f (p.f a)
  undo a := p.undo (q.undo a)
  leftInv a := by rw [q.leftInv, p.leftInv]
  rightInv a := by rw [p.rightInv, q.rightInv]

section Palette

variable [DecidableEq A]

def exchange (a b t : A) : A := if t = a then b else if t = b then a else t

theorem exchange_twice (a b t : A) : exchange a b (exchange a b t) = t := by
  by_cases ha : t = a
  · subst t
    by_cases h : b = a <;> simp [exchange, h]
  by_cases hb : t = b
  · subst t
    simp [exchange, ha]
  · simp [exchange, ha, hb]

def transposition (a b : A) : Renaming A :=
  ⟨exchange a b, exchange a b, exchange_twice a b, exchange_twice a b⟩

/-- 在任意有限色表上逐色校正。每步至多做一次换位，已校正的色类不受影响。 -/
theorem align_list {B : V → Prop} {c d : V → A}
    (h : Pattern B c d) (palette : List A) :
    ∃ p : Renaming A, ∀ x, B x → c x ∈ palette → p.f (c x) = d x := by
  induction palette with
  | nil => exact ⟨.identity A, by simp⟩
  | cons a tail ih =>
    obtain ⟨p, hp⟩ := ih
    by_cases used : ∃ z, B z ∧ c z = a
    · obtain ⟨z, hz, rfl⟩ := used
      refine ⟨p.thenDo (transposition (p.f (c z)) (d z)), ?_⟩
      intro x hx mem
      change exchange (p.f (c z)) (d z) (p.f (c x)) = d x
      by_cases eq : c x = c z
      · simp [exchange, eq, (h x z hx hz).mp eq]
      · have old := hp x hx ((List.mem_cons.mp mem).resolve_left eq)
        have n₁ : p.f (c x) ≠ p.f (c z) := fun e => eq (p.inj e)
        have n₂ : p.f (c x) ≠ d z := fun e => eq ((h x z hx hz).mpr (old.symm.trans e))
        rw [exchange, ite_eq_right n₁, ite_eq_right n₂, old]
    · refine ⟨p, ?_⟩
      intro x hx mem
      exact hp x hx ((List.mem_cons.mp mem).resolve_left (fun e => used ⟨x, hx, e⟩))

end Palette

/-- 两位颜色的定义域全覆盖。此处未列举任何顶点、图或边界构型。 -/
theorem color_mem (c : Color) :
    c ∈ [(false,false), (false,true), (true,false), (true,true)] := by
  obtain ⟨a,b⟩ := c
  cases a <;> cases b <;> simp

theorem align_iff {B : V → Prop} {c d : V → Color} :
    Pattern B c d ↔ ∃ p : Renaming Color, ∀ x, B x → p.f (c x) = d x := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := align_list h [(false,false), (false,true), (true,false), (true,true)]
    exact ⟨p, fun x hx => hp x hx (color_mem (c x))⟩
  · rintro ⟨p,hp⟩ x y hx hy
    rw [← hp x hx, ← hp y hy]
    exact ⟨congrArg p.f, p.inj⟩

def Proper (E : V → V → Prop) (c : V → Color) : Prop :=
  ∀ x y, E x y → c x ≠ c y

def Colorable (E : V → V → Prop) : Prop := ∃ c, Proper E c

def Active (E : V → V → Prop) (x : V) : Prop :=
  ∃ y, E x y ∨ E y x

def Seam (E F : V → V → Prop) (x : V) : Prop :=
  Active E x ∧ Active F x

def Join (E F : V → V → Prop) (x y : V) : Prop := E x y ∨ F x y

variable {E F : V → V → Prop} {c d : V → Color}

theorem Proper.rename (h : Proper E c) (p : Renaming Color) :
    Proper E (fun x => p.f (c x)) :=
  fun x y e eq => h x y e (p.inj eq)

/-- 不要求两张图连通，边界也可以为空。固定左图，整体重命名右图。 -/
theorem glue (hc : Proper E c) (hd : Proper F d) (hp : Pattern (Seam E F) d c) :
    ∃ (p : Renaming Color) (w : V → Color),
      Proper (Join E F) w ∧ (∀ x, Active E x → w x = c x) ∧
      (∀ x, Active F x → w x = p.f (d x)) := by
  classical
  obtain ⟨p, ok⟩ := align_iff.mp hp
  let w := fun x => if Active E x then c x else p.f (d x)
  have l : ∀ x, Active E x → w x = c x := fun x hx => ite_eq_left hx
  have r : ∀ x, Active F x → w x = p.f (d x) := by
    intro x hx
    by_cases e : Active E x
    · exact (l x e).trans (ok x ⟨e,hx⟩).symm
    · exact ite_eq_right e
  refine ⟨p, w, ?_, l, r⟩
  intro x y e
  cases e with
  | inl a =>
    rw [l x ⟨y, Or.inl a⟩, l y ⟨x, Or.inr a⟩]
    exact hc x y a
  | inr a =>
    rw [r x ⟨y, Or.inl a⟩, r y ⟨x, Or.inr a⟩]
    exact hd.rename p x y a

theorem glue_iff :
    Colorable (Join E F) ↔
    ∃ c d, Proper E c ∧ Proper F d ∧ Pattern (Seam E F) d c := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, w, fun x y a => hw x y (Or.inl a), fun x y a => hw x y (Or.inr a),
      fun _ _ _ _ => Iff.rfl⟩
  · rintro ⟨_, _, hc, hd, hp⟩
    obtain ⟨_, w, hw, _⟩ := glue hc hd hp
    exact ⟨w, hw⟩

/-- 两侧都把边界连成团时，已知的合法着色一定可以协调。 -/
theorem clique_iff
    (clique : ∀ x y, Seam E F x → Seam E F y → x ≠ y → E x y ∧ F x y) :
    Colorable (Join E F) ↔ Colorable E ∧ Colorable F := by
  rw [glue_iff]
  constructor
  · rintro ⟨c,d,hc,hd,_⟩
    exact ⟨⟨c,hc⟩,⟨d,hd⟩⟩
  · rintro ⟨⟨c,hc⟩,⟨d,hd⟩⟩
    refine ⟨c,d,hc,hd,?_⟩
    intro x y hx hy
    by_cases e : x = y
    · subst y
      simp
    · obtain ⟨l,r⟩ := clique x y hx hy e
      exact ⟨fun eq => False.elim (hd x y r eq), fun eq => False.elim (hc x y l eq)⟩

/-! ## 边界信息和未来可区分性 -/

variable {W : Type} {B : V → Prop}

def Realizes (E : V → V → Prop) (B : V → Prop) (q : V → Color) : Prop :=
  ∃ c, Proper E c ∧ Pattern B c q

def SameProfiles (B : V → Prop) (E F : V → V → Prop) : Prop :=
  ∀ q, Realizes E B q ↔ Realizes F B q

theorem realizes_iff {q : V → Color} :
    Realizes E B q ↔ ∃ c, Proper E c ∧ ∀ x, B x → c x = q x := by
  constructor
  · rintro ⟨d,hd,hq⟩
    obtain ⟨p, hp⟩ := align_iff.mp hq
    exact ⟨_, hd.rename p, hp⟩
  · rintro ⟨d,hd,hq⟩
    exact ⟨d,hd,align_iff.mpr ⟨.identity Color, hq⟩⟩

/-- 旧顶点放在左侧，环境新添的顶点放在右侧。 -/
def Embed (E : V → V → Prop) : V ⊕ W → V ⊕ W → Prop
  | .inl x, .inl y => E x y
  | _, _ => False

def Visible (B : V → Prop) : V ⊕ W → Prop
  | .inl x => B x
  | .inr _ => True

def Admissible (B : V → Prop) (G : V ⊕ W → V ⊕ W → Prop) : Prop :=
  ∀ x y, G x y → Visible B x ∧ Visible B y ∧ x ≠ y ∧ G y x

/-- 所有只通过边界接入的无自环无向图。环境本身不要求平面。 -/
def SameFutures (B : V → Prop) (E F : V → V → Prop) : Prop :=
  ∀ (W : Type) (G : V ⊕ W → V ⊕ W → Prop), Admissible B G →
    (Colorable (Join (Embed E) G) ↔ Colorable (Join (Embed F) G))

/-- 重做内部着色，所有可见顶点保持原色。此方向只用到接口条件。 -/
theorem transfer {G : V ⊕ W → V ⊕ W → Prop}
    (keep : ∀ q, Realizes E B q → Realizes F B q)
    (access : ∀ x y, G x y → Visible B x ∧ Visible B y) :
    Colorable (Join (Embed E) G) → Colorable (Join (Embed F) G) := by
  rintro ⟨w,hw⟩
  let q := fun v => w (.inl v)
  have orig : Proper E q := fun x y e => hw (.inl x) (.inl y) (Or.inl e)
  have repr : Realizes E B q := ⟨q, orig, fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨u, hu, same⟩ := realizes_iff.mp (keep q repr)
  let w' : V ⊕ W → Color := Sum.elim u (fun k => w (.inr k))
  have fixed : ∀ x, Visible B x → w' x = w x := by
    rintro (v | k) hx
    · exact same v hx
    · rfl
  refine ⟨w', ?_⟩
  intro x y e
  cases e with
  | inl a =>
    cases x <;> cases y <;> simp only [Embed] at a
    exact hu _ _ a
  | inr a =>
    obtain ⟨l,r⟩ := access x y a
    rw [fixed x l, fixed y r]
    exact hw x y (Or.inr a)

/-- 四个新锚点两两相邻。每个边界点连向目标颜色以外的三个锚点。 -/
def Probe (B : V → Prop) (q : V → Color) : V ⊕ Color → V ⊕ Color → Prop
  | .inr a, .inr b => a ≠ b
  | .inl x, .inr b => B x ∧ q x ≠ b
  | .inr a, .inl y => B y ∧ q y ≠ a
  | .inl _, .inl _ => False

theorem probe_admissible (B : V → Prop) (q : V → Color) :
    Admissible B (Probe B q) := by
  rintro (x | a) (y | b) e
  · exact False.elim e
  · exact ⟨e.1, trivial, ⟨by simp, e⟩⟩
  · exact ⟨trivial, e.1, ⟨by simp, e⟩⟩
  · exact ⟨trivial, trivial, fun h => e (Sum.inr.inj h), Ne.symm e⟩

/-- 在同一个有限色表上，单射覆盖所有颜色。这也可从对齐定理得到。 -/
theorem onto_of_inj (a : Color → Color) (hinj : ∀ i j, a i = a j → i = j)
    (t : Color) : ∃ i, a i = t := by
  have h : Pattern (fun _ => True) id a :=
    fun i j _ _ => ⟨congrArg a, hinj i j⟩
  obtain ⟨p,hp⟩ := align_iff.mp h
  exact ⟨p.undo t, (hp (p.undo t) trivial).symm.trans (p.rightInv t)⟩

/-- 每个问题都有一个精确的后续测试。四个锚点已足够。 -/
theorem probe_iff (E : V → V → Prop) (B : V → Prop) (q : V → Color) :
    Colorable (Join (Embed E) (Probe B q)) ↔ Realizes E B q := by
  constructor
  · rintro ⟨w,hw⟩
    let a : Color → Color := fun i => w (.inr i)
    have inj : ∀ i j, a i = a j → i = j := by
      intro i j eq
      exact Classical.byContradiction (fun ne => hw (.inr i) (.inr j) (Or.inr ne) eq)
    have pinned : ∀ x, B x → w (.inl x) = a (q x) := by
      intro x hx
      obtain ⟨i, hi⟩ := onto_of_inj a inj (w (.inl x))
      have eq : q x = i := Classical.byContradiction
        (fun ne => hw (.inl x) (.inr i) (Or.inr ⟨hx,ne⟩) hi.symm)
      rw [eq]
      exact hi.symm
    refine ⟨fun x => w (.inl x), fun x y e => hw (.inl x) (.inl y) (Or.inl e), ?_⟩
    intro x y hx hy
    change w (.inl x) = w (.inl y) ↔ q x = q y
    rw [pinned x hx, pinned y hy]
    exact ⟨inj _ _, congrArg a⟩
  · intro h
    obtain ⟨c,hc,hq⟩ := realizes_iff.mp h
    refine ⟨Sum.elim c id, ?_⟩
    rintro (x | a) (y | b) e
    · exact hc x y (e.resolve_right id)
    · obtain ⟨hx,ne⟩ := e.resolve_left id
      exact fun eq => ne ((hq x hx).symm.trans eq)
    · obtain ⟨hy,ne⟩ := e.resolve_left id
      exact fun eq => ne ((hq y hy).symm.trans eq.symm)
    · exact e.resolve_left id

/-- 对任意简单图环境，边界同色关系的可实现集合是可替换性的充要条件。 -/
theorem profiles_iff_futures :
    SameProfiles B E F ↔ SameFutures B E F := by
  constructor
  · intro profiles W G ok
    have vis : ∀ x y, G x y → Visible B x ∧ Visible B y := by
      intro x y e
      exact ⟨(ok x y e).1, (ok x y e).2.1⟩
    exact ⟨transfer (fun q => (profiles q).mp) vis,
      transfer (fun q => (profiles q).mpr) vis⟩
  · intro indist q
    rw [← probe_iff E B q, ← probe_iff F B q]
    exact indist Color (Probe B q) (probe_admissible B q)

end Xinghan.Boundary
