import SwitchSieve

/-!
# 阻挡事件的局部消元

每个事件逐位给出允许值。所有位同时满足时，这条路形成阻挡。
避开一条路就是至少有一位不满足，避开整表便是这些子句的合取。
允许某位没有可取值，此时整条事件永远不会发生。

消去 x 时只合并强制 x 为相反取值的两条阻挡。新事件保留在同一索引类型上，
但不再限制 x。推理对任意事件列成立，不需要生成所有布尔赋值。
-/

namespace Xinghan.Clauses

open Classical

variable {I J : Type}

abbrev Event (I : Type) := I → Bool → Prop

def Fires (E : Event I) (σ : I → Bool) : Prop := ∀ i, E i (σ i)

def Avoids (L : List (Event I)) (σ : I → Bool) : Prop := ∀ E ∈ L, ¬ Fires E σ

def Exit (L : List (Event I)) : Prop := ∃ σ, Avoids L σ

theorem avoids_iff (L : List (Event I)) (σ : I → Bool) :
    Avoids L σ ↔ ¬ Sieve.hit L Fires σ := by
  constructor
  · rintro away ⟨E,m,hit⟩
    exact away E m hit
  · exact fun away E m hit => away ⟨E,m,hit⟩

theorem avoids_cnf (L : List (Event I)) (σ : I → Bool) :
    Avoids L σ ↔ ∀ E ∈ L, ∃ i, ¬ E i (σ i) := by
  simp only [Avoids,Fires,not_forall]

theorem mem_restrict {R : List J} {guard : J → Prop} {r : J} :
    r ∈ Sieve.restrictTo R guard ↔ r ∈ R ∧ guard r := by
  simp [Sieve.restrictTo]

/-- 静态条件失败时整条事件应被删除。这也适用于空的开关类型。 -/
theorem exit_filtered_iff (R : List J) (guard : J → Prop) (allowed : J → Event I) :
    Exit ((Sieve.restrictTo R guard).map allowed) ↔
      ∃ σ : I → Bool, ∀ r ∈ R, ¬ (guard r ∧ ∀ i, allowed r i (σ i)) := by
  constructor
  · rintro ⟨σ,away⟩
    refine ⟨σ,?_⟩
    rintro r m ⟨g,h⟩
    exact away _ (List.mem_map.mpr ⟨r,mem_restrict.mpr ⟨m,g⟩,rfl⟩) h
  · rintro ⟨σ,away⟩
    refine ⟨σ,?_⟩
    intro E m h
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp m
    obtain ⟨rmem,g⟩ := mem_restrict.mp mem
    exact away r rmem ⟨g,h⟩

/-! ## 一步 Davis–Putnam 消元 -/

def Free (x : I) (E : Event I) : Prop := ∀ b, E x b

noncomputable def keep (x : I) (L : List (Event I)) :=
  Sieve.restrictTo L (Free x)

noncomputable def side (x : I) (b : Bool) (L : List (Event I)) :=
  Sieve.restrictTo L (fun E => E x b ∧ ¬ E x (!b))

def join (x : I) (A B : Event I) : Event I :=
  fun i b => i ≠ x → A i b ∧ B i b

noncomputable def elim (x : I) (L : List (Event I)) : List (Event I) :=
  keep x L ++ (side x false L).flatMap fun A => (side x true L).map (join x A)

noncomputable def setBit (x : I) (b : Bool) (σ : I → Bool) (i : I) :=
  if i = x then b else σ i

theorem fires_set (E : Event I) (x : I) (b : Bool) (σ : I → Bool) :
    Fires E (setBit x b σ) ↔ E x b ∧ ∀ i, i ≠ x → E i (σ i) := by
  constructor
  · intro h
    exact ⟨by simpa [setBit] using h x,fun i ne => by simpa [setBit,ne] using h i⟩
  · rintro ⟨hx,rest⟩ i
    by_cases e : i = x
    · simpa [setBit,e] using hx
    · simpa [setBit,e] using rest i e

theorem mem_elim {x : I} {L : List (Event I)} {E : Event I} :
    E ∈ elim x L ↔ (E ∈ L ∧ Free x E) ∨
      ∃ A ∈ side x false L, ∃ B ∈ side x true L, join x A B = E := by
  simp only [elim,List.mem_append,keep,mem_restrict,List.mem_flatMap,List.mem_map]

theorem free_elim {x : I} {L : List (Event I)} {E : Event I} (m : E ∈ elim x L) :
    Free x E := by
  rcases mem_elim.mp m with ⟨_,h⟩ | ⟨_,_,_,_,rfl⟩
  · exact h
  · exact fun _ ne => False.elim (ne rfl)

/-- 固定其余位。消元后的阻挡恰好意味着 x 无论取哪一值都被阻挡。 -/
theorem hit_elim (x : I) (L : List (Event I)) (σ : I → Bool) :
    Sieve.hit (elim x L) Fires σ ↔
      Sieve.hit L Fires (setBit x false σ) ∧ Sieve.hit L Fires (setBit x true σ) := by
  constructor
  · rintro ⟨E,m,h⟩
    rcases mem_elim.mp m with ⟨mem,free⟩ | ⟨A,ma,B,mb,rfl⟩
    · have any (b) : Sieve.hit L Fires (setBit x b σ) :=
        ⟨E,mem,(fires_set E x b σ).mpr ⟨free b,fun i _ => h i⟩⟩
      exact ⟨any false,any true⟩
    · obtain ⟨a,ha,_⟩ := mem_restrict.mp ma
      obtain ⟨b,hb,_⟩ := mem_restrict.mp mb
      exact ⟨⟨A,a,(fires_set A x false σ).mpr ⟨ha,fun i ne => (h i ne).1⟩⟩,
        ⟨B,b,(fires_set B x true σ).mpr ⟨hb,fun i ne => (h i ne).2⟩⟩⟩
  · rintro ⟨⟨A,ma,ha⟩,⟨B,mb,hb⟩⟩
    obtain ⟨ax,ao⟩ := (fires_set A x false σ).mp ha
    obtain ⟨bx,bo⟩ := (fires_set B x true σ).mp hb
    have stay (E : Event I) (m : E ∈ L) (free : Free x E)
        (rest : ∀ i, i ≠ x → E i (σ i)) : Sieve.hit (elim x L) Fires σ := by
      refine ⟨E,mem_elim.mpr (.inl ⟨m,free⟩),?_⟩
      intro i
      by_cases e : i = x
      · subst i
        exact free _
      · exact rest i e
    by_cases at' : A x true
    · exact stay A ma (by intro b; cases b; exact ax; exact at') ao
    by_cases bf : B x false
    · exact stay B mb (by intro b; cases b; exact bf; exact bx) bo
    exact ⟨join x A B,mem_elim.mpr (.inr ⟨A,mem_restrict.mpr ⟨ma,ax,at'⟩,
      B,mem_restrict.mpr ⟨mb,bx,bf⟩,rfl⟩),fun i ne => ⟨ao i ne,bo i ne⟩⟩

/-- 若 x 取 false 会被阻挡，就取 true。只改这一位。 -/
noncomputable def extend (x : I) (L : List (Event I)) (σ : I → Bool) :=
  setBit x (if Sieve.hit L Fires (setBit x false σ) then true else false) σ

theorem extend_other (x : I) (L : List (Event I)) (σ : I → Bool) {i : I} (ne : i ≠ x) :
    extend x L σ i = σ i := by simp [extend,setBit,ne]

theorem extend_avoids {x : I} {L : List (Event I)} {σ : I → Bool}
    (h : Avoids (elim x L) σ) : Avoids L (extend x L σ) := by
  rw [avoids_iff,hit_elim] at h
  rw [avoids_iff,extend]
  split
  · exact fun ht => h ⟨by assumption,ht⟩
  · assumption

theorem project_avoids (x : I) {L : List (Event I)} {σ : I → Bool}
    (h : Avoids L σ) : Avoids (elim x L) σ := by
  rw [avoids_iff] at h
  rw [avoids_iff,hit_elim]
  intro both
  have any (b : Bool) : Sieve.hit L Fires (setBit x b σ) := by
    cases b
    · exact both.1
    · exact both.2
  have eq : setBit x (σ x) σ = σ := by
    funext i
    by_cases e : i = x <;> simp [setBit,e]
  exact h (eq ▸ any (σ x))

theorem elim_iff (x : I) (L : List (Event I)) : Exit (elim x L) ↔ Exit L :=
  ⟨fun ⟨σ,h⟩ => ⟨extend x L σ,extend_avoids h⟩,fun ⟨σ,h⟩ => ⟨σ,project_avoids x h⟩⟩

/-! ## 计数接口

消元保持出口的存在性，却会改变出口数。消元后的容斥值计算的是两种延拓均被阻挡的底表位置数。
-/

theorem full_elim (x : I) (L : List (Event I)) (u : List (I → Bool)) :
    Sieve.full u (elim x L) Fires =
      (Sieve.count u (fun σ => Sieve.hit L Fires (setBit x false σ) ∧
        Sieve.hit L Fires (setBit x true σ)) : Int) := by
  rw [← Sieve.inclusion_exclusion]
  exact congrArg (fun n : Nat => (n : Int)) (Sieve.count_congr (fun σ _ => hit_elim x L σ))

theorem count_short {u : List J} {P : J → Prop} {j : J} (m : j ∈ u) (miss : ¬ P j) :
    Sieve.count u P < u.length := by
  refine Nat.lt_of_le_of_ne (Sieve.count_le u P) ?_
  intro eq
  unfold Sieve.count Sieve.restrictTo at eq
  exact miss (of_decide_eq_true (List.length_filter_eq_length_iff.mp eq j m))

theorem full_lt_iff (L : List (Event I)) {u : List (I → Bool)} (all : ∀ σ, σ ∈ u) :
    Sieve.full u L Fires < (u.length : Int) ↔ Exit L := by
  rw [← Sieve.inclusion_exclusion]
  constructor
  · intro lt
    apply Classical.byContradiction
    intro bad
    have every (σ) (_ : σ ∈ u) : Sieve.hit L Fires σ :=
      Classical.byContradiction (fun away => bad ⟨σ,(avoids_iff L σ).mpr away⟩)
    rw [Sieve.count_all every] at lt
    exact (Int.lt_irrefl _) lt
  · rintro ⟨σ,h⟩
    exact Int.ofNat_lt.mpr (count_short (all σ) ((avoids_iff L σ).mp h))

/-! ## 任意消元顺序及反向求解 -/

noncomputable def reduce : List I → List (Event I) → List (Event I)
  | [], L => L
  | x :: xs, L => reduce xs (elim x L)

noncomputable def recover : List I → List (Event I) → (I → Bool) → I → Bool
  | [], _, σ => σ
  | x :: xs, L, σ => extend x L (recover xs (elim x L) σ)

theorem recover_avoids {xs : List I} {L : List (Event I)} {σ : I → Bool}
    (h : Avoids (reduce xs L) σ) : Avoids L (recover xs L σ) := by
  induction xs generalizing L with
  | nil => exact h
  | cons x xs ih => exact extend_avoids (ih (L := elim x L) h)

theorem reduce_iff (xs : List I) (L : List (Event I)) : Exit (reduce xs L) ↔ Exit L := by
  induction xs generalizing L with
  | nil => exact Iff.rfl
  | cons x xs ih => exact (ih (elim x L)).trans (elim_iff x L)

theorem still_free {x y : I} {L : List (Event I)} (h : ∀ E ∈ L, Free x E)
    (E : Event I) (m : E ∈ elim y L) : Free x E := by
  rcases mem_elim.mp m with ⟨mem,_⟩ | ⟨A,ma,B,mb,rfl⟩
  · exact h E mem
  · exact fun b _ => ⟨h A (mem_restrict.mp ma).1 b,h B (mem_restrict.mp mb).1 b⟩

theorem free_reduce {x : I} (xs : List I) (L : List (Event I))
    (h : x ∈ xs ∨ ∀ E ∈ L, Free x E) : ∀ E ∈ reduce xs L, Free x E := by
  induction xs generalizing L with
  | nil => exact h.resolve_left List.not_mem_nil
  | cons y xs ih =>
    apply ih (elim y L)
    rcases h with m | old
    · rcases List.mem_cons.mp m with rfl | tail
      · exact .inr (fun _ m => free_elim m)
      · exact .inl tail
    · exact .inr (still_free old)

/-- 所有坐标都消去后，残存的每个事件一定是恒真事件。表为空才有出口。 -/
theorem exit_iff_empty {xs : List I} (all : ∀ i, i ∈ xs) (L : List (Event I)) :
    Exit L ↔ reduce xs L = [] := by
  rw [← reduce_iff xs L]
  constructor
  · rintro ⟨σ,away⟩
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro E m
    exact away E m (fun i => free_reduce xs L (.inl (all i)) E m (σ i))
  · intro empty
    rw [empty]
    exact ⟨fun _ => false,by simp [Avoids]⟩

/-! ## 不产生新事件的剥离

若约束 x 的事件都拒绝同一安全值，令 x 取此值即可同时避开它们。
每步删除至少一个事件，未限制 x 的事件原样保留。
-/

def Pure (x : I) (safe : Bool) (L : List (Event I)) : Prop :=
  ∀ E ∈ L, E x safe → Free x E

def Used (x : I) (L : List (Event I)) : Prop :=
  ∃ E ∈ L, ¬ Free x E

/-- 只有一种事件限制 x。允许它在表中重复出现。 -/
def Leaf (x : I) (L : List (Event I)) : Prop :=
  ∃ E ∈ L, ¬ Free x E ∧ ∀ F ∈ L, ¬ Free x F → F = E

theorem leaf_pure {x : I} {L : List (Event I)} (h : Leaf x L) :
    ∃ b, Pure x b L ∧ Used x L := by
  obtain ⟨E,m,notFree,unique⟩ := h
  obtain ⟨b,miss⟩ := not_forall.mp notFree
  refine ⟨b,?_,E,m,notFree⟩
  intro F n accepts
  apply Classical.byContradiction
  intro nf
  exact miss (unique F n nf ▸ accepts)

theorem pure_avoids {x : I} {b : Bool} {L : List (Event I)} {σ : I → Bool}
    (p : Pure x b L) (h : Avoids (keep x L) σ) : Avoids L (setBit x b σ) := by
  intro E m hit
  obtain ⟨hx,rest⟩ := (fires_set E x b σ).mp hit
  have free := p E m hx
  apply h E (mem_restrict.mpr ⟨m,free⟩)
  intro i
  by_cases e : i = x
  · subst i
    exact free _
  · exact rest i e

theorem pure_iff {x : I} {b : Bool} {L : List (Event I)} (p : Pure x b L) :
    Exit (keep x L) ↔ Exit L := by
  constructor
  · rintro ⟨σ,h⟩
    exact ⟨_,pure_avoids p h⟩
  · rintro ⟨σ,h⟩
    exact ⟨σ,fun E m => h E (mem_restrict.mp m).1⟩

theorem keep_short {x : I} {L : List (Event I)} (u : Used x L) :
    (keep x L).length < L.length := by
  obtain ⟨_,m,no⟩ := u
  exact count_short m no

inductive Peelable : List (Event I) → Prop where
  | nil : Peelable []
  | step {L : List (Event I)} (x : I) (safe : Bool) (p : Pure x safe L)
      (used : Used x L) (tail : Peelable (keep x L)) : Peelable L

theorem Peelable.leaf {x : I} {L : List (Event I)} (h : Leaf x L)
    (tail : Peelable (keep x L)) : Peelable L := by
  obtain ⟨b,p,u⟩ := leaf_pure h
  exact .step x b p u tail

theorem exit_of_peelable {L : List (Event I)} (h : Peelable L) : Exit L := by
  induction h with
  | nil => exact ⟨fun _ => false,by simp [Avoids]⟩
  | step _ _ p _ _ ih => exact (pure_iff p).mp ih

/-- 若每个非空子族都有可剥离的坐标，则可一直删除至空表。 -/
theorem peelable_of_subfamilies {L : List (Event I)}
    (h : ∀ M : List (Event I), M ⊆ L → M ≠ [] → ∃ x b, Pure x b M ∧ Used x M) :
    Peelable L := by
  by_cases empty : L = []
  · subst L
    exact .nil
  obtain ⟨x,b,p,u⟩ := h L (fun _ m => m) empty
  refine .step x b p u (peelable_of_subfamilies ?_)
  exact fun M sub => h M (fun _ m => (mem_restrict.mp (sub m)).1)
termination_by L.length
decreasing_by exact keep_short u

theorem exit_of_leaves {L : List (Event I)}
    (h : ∀ M : List (Event I), M ⊆ L → M ≠ [] → ∃ x, Leaf x M) : Exit L := by
  apply exit_of_peelable
  apply peelable_of_subfamilies
  intro M sub nonempty
  obtain ⟨x,leaf⟩ := h M sub nonempty
  exact ⟨x,leaf_pure leaf⟩

/-! ## 无出口时的必要条件

先去掉被其余事件覆盖的事件。每个保留事件都有一个只命中它的见证。
翻动该见证的任一受限位，必然撞到一个在该位要求相反的事件。
这两条事件对其余各位有共同见证，因而它们的合并确实非空。
-/

def Private (L : List (Event I)) (E : Event I) (σ : I → Bool) : Prop :=
  Fires E σ ∧ ∀ F ∈ L, Fires F σ → F = E

def Irredundant (L : List (Event I)) : Prop := ∀ E ∈ L, ∃ σ, Private L E σ

theorem blocked {L : List (Event I)} (bad : ¬ Exit L) (σ : I → Bool) :
    Sieve.hit L Fires σ :=
  Classical.byContradiction (fun h => bad ⟨σ,(avoids_iff L σ).mpr h⟩)

theorem irredundant_of_no_exit {L : List (Event I)} (bad : ¬ Exit L) :
    ∃ M : List (Event I), M ⊆ L ∧ ¬ Exit M ∧ Irredundant M := by
  by_cases minimal : Irredundant L
  · exact ⟨L,fun _ m => m,bad,minimal⟩
  obtain ⟨E,no⟩ := not_forall.mp minimal
  have m : E ∈ L := Classical.byContradiction (fun out =>
    no (fun mem => False.elim (out mem)))
  let rest := Sieve.restrictTo L (fun F => F ≠ E)
  have short : rest.length < L.length := count_short (P := fun F => F ≠ E) m (fun ne => ne rfl)
  have still : ¬ Exit rest := by
    rintro ⟨σ,away⟩
    have only (F) (mem : F ∈ L) (fire : Fires F σ) : F = E :=
      Classical.byContradiction (fun ne => away F (mem_restrict.mpr ⟨mem,ne⟩) fire)
    obtain ⟨F,n,h⟩ := blocked bad σ
    exact no (fun _ => ⟨σ,only F n h ▸ h,only⟩)
  obtain ⟨M,sub,badM,ir⟩ := irredundant_of_no_exit still
  exact ⟨M,fun _ n => (mem_restrict.mp (sub n)).1,badM,ir⟩
termination_by L.length
decreasing_by exact short

theorem bit_pair (a b : Bool) : a = b ∨ a = !b := by
  cases a <;> cases b <;> simp

theorem private_flip {L : List (Event I)} {E : Event I} {x : I} {σ : I → Bool}
    (bad : ¬ Exit L) (m : E ∈ L) (w : Private L E σ) (nf : ¬ Free x E) :
    E ∈ side x (σ x) L ∧
    ∃ F ∈ side x (!(σ x)) L, Fires F (setBit x (!(σ x)) σ) ∧ Fires (join x E F) σ := by
  have forbid : ¬ E x (!(σ x)) := by
    intro other
    apply nf
    intro b
    rcases bit_pair b (σ x) with e|e
    · exact e.symm ▸ w.1 x
    · exact e.symm ▸ other
  obtain ⟨F,n,h⟩ := blocked bad (setBit x (!(σ x)) σ)
  obtain ⟨yes,rest⟩ := (fires_set F x (!(σ x)) σ).mp h
  have no : ¬ F x (σ x) := by
    intro accept
    have before : Fires F σ := by
      intro i
      by_cases eq : i = x
      · subst i
        exact accept
      · exact rest i eq
    exact forbid (w.2 F n before ▸ yes)
  refine ⟨mem_restrict.mpr ⟨m,w.1 x,forbid⟩,F,?_,h,fun i ne => ⟨w.1 i,rest i ne⟩⟩
  exact mem_restrict.mpr ⟨n,yes,by simpa using no⟩

theorem core_of_no_exit {L : List (Event I)} (bad : ¬ Exit L) :
    ∃ M : List (Event I), M ⊆ L ∧ M ≠ [] ∧ ¬ Exit M ∧ Irredundant M ∧
      ∀ x, Used x M → ∀ b, ∃ E, E ∈ side x b M := by
  obtain ⟨M,sub,still,ir⟩ := irredundant_of_no_exit bad
  refine ⟨M,sub,?_,still,ir,?_⟩
  · intro empty
    exact still ⟨fun _ => false,by simp [empty,Avoids]⟩
  · rintro x ⟨E,m,nf⟩ b
    obtain ⟨σ,w⟩ := ir E m
    obtain ⟨h,F,k,_⟩ := private_flip still m w nf
    rcases bit_pair b (σ x) with e|e
    · exact ⟨E,e.symm ▸ h⟩
    · exact ⟨F,e.symm ▸ k⟩

end Xinghan.Clauses
