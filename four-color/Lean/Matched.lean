import ClauseSurgery

/-!
# 给每个阻挡事件分配一个不同的受限开关

事件按列表位置区分。若同一事件出现两次，匹配也要分配两个不同的坐标。
允许只给出部分可用坐标，计数时这张坐标表须无重复。
Hall 条件对这种匹配充要。能够找到匹配就可以在每个指定坐标取一个禁止值，
从而避开所有事件。避免所有事件本身未必需要一个匹配。
-/

namespace Xinghan.Clauses

open Classical

variable {I J : Type} {ids xs : List I} {L M : List (Event I)}

/-- 按顺序把每个事件与一个受限坐标配对。 -/
inductive Fits : List (Event I) → List I → Prop where
  | nil : Fits [] []
  | cons {E : Event I} {x : I} {L : List (Event I)} {xs : List I}
      (limited : ¬ Free x E) (tail : Fits L xs) : Fits (E :: L) (x :: xs)

def Matched (ids : List I) (L : List (Event I)) : Prop :=
  ∃ xs : List I, xs.Nodup ∧ xs ⊆ ids ∧ Fits L xs

def Hall (ids : List I) (L : List (Event I)) : Prop :=
  ∀ M : List (Event I), M.Sublist L → M.length ≤ Sieve.count ids (fun x => Used x M)

theorem Fits.avoid (h : Fits L xs) (nd : xs.Nodup) (σ : I → Bool) :
    ∃ τ : I → Bool, Avoids L τ ∧ ∀ x, x ∉ xs → τ x = σ x := by
  induction h generalizing σ with
  | nil => exact ⟨σ,by simp [Avoids],fun _ _ => rfl⟩
  | @cons E x L xs limited _ ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    obtain ⟨b,ban⟩ := not_forall.mp limited
    obtain ⟨τ,safe,other⟩ := ih unique (setBit x b σ)
    refine ⟨τ,?_,?_⟩
    · intro F m hit
      rcases List.mem_cons.mp m with rfl|n
      · have eq : τ x = b := by simpa [setBit] using other x fresh
        exact ban (eq ▸ hit x)
      · exact safe F n hit
    · intro y miss
      have ne : y ≠ x := fun e => miss (List.mem_cons.mpr (.inl e))
      simpa [setBit,ne] using other y (fun m => miss (List.mem_cons_of_mem _ m))

theorem exit_of_matched (m : Matched ids L) : Exit L := by
  obtain ⟨xs,nd,_,fits⟩ := m
  obtain ⟨τ,h,_⟩ := fits.avoid nd (fun _ => false)
  exact ⟨τ,h⟩

theorem Fits.length (h : Fits L xs) : L.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Fits.used (h : Fits L xs) {x : I} (m : x ∈ xs) : Used x L := by
  induction h with
  | nil => exact False.elim (List.not_mem_nil m)
  | cons limited _ ih =>
    rcases List.mem_cons.mp m with rfl|n
    · exact ⟨_,List.mem_cons_self,limited⟩
    obtain ⟨E,mem,nf⟩ := ih n
    exact ⟨E,List.mem_cons_of_mem _ mem,nf⟩

theorem Fits.restrict (h : Fits L xs) (sub : M.Sublist L) :
    ∃ ys : List I, ys.Sublist xs ∧ Fits M ys := by
  induction sub generalizing xs with
  | slnil =>
    cases h
    exact ⟨[],.slnil,.nil⟩
  | cons _ _ ih =>
    cases h with
    | cons _ tail =>
      obtain ⟨ys,m,f⟩ := ih tail
      exact ⟨ys,.cons _ m,f⟩
  | cons_cons _ _ ih =>
    cases h with
    | cons n tail =>
      obtain ⟨ys,m,f⟩ := ih tail
      exact ⟨_ :: ys,.cons_cons _ m,.cons n f⟩

theorem hall_of_matched (m : Matched ids L) : Hall ids L := by
  obtain ⟨xs,nd,sub,h⟩ := m
  intro M ml
  obtain ⟨ys,s,f⟩ := h.restrict ml
  rw [f.length]
  apply (nd.sublist s).length_le_of_subset
  intro x n
  exact mem_restrict.mpr ⟨sub (s.subset n),f.used n⟩

/-! ## 在原顺序中分出一张子表及其补表 -/

inductive Split : List J → List J → List J → Prop where
  | nil : Split [] [] []
  | left {T U R : List J} (v : J) (tail : Split T U R) : Split (v :: T) U (v :: R)
  | right {T U R : List J} (v : J) (tail : Split T U R) : Split T (v :: U) (v :: R)

theorem split_of_sublist {T R : List J} (h : T.Sublist R) :
    ∃ U, Split T U R := by
  induction h with
  | slnil => exact ⟨[],.nil⟩
  | cons v _ ih =>
    obtain ⟨U,s⟩ := ih
    exact ⟨v :: U,.right v s⟩
  | cons_cons v _ ih =>
    obtain ⟨U,s⟩ := ih
    exact ⟨U,.left v s⟩

theorem Split.length {T U R : List J} (h : Split T U R) :
    R.length = T.length + U.length := by
  induction h with
  | nil => rfl
  | left _ _ ih | right _ _ ih => simp only [List.length_cons]; omega

theorem Split.mem {T U R : List J} (h : Split T U R) (v : J) :
    v ∈ R ↔ v ∈ T ∨ v ∈ U := by
  induction h with
  | nil => simp
  | left _ _ ih => simp only [List.mem_cons,ih,or_assoc]
  | right _ _ ih => simp only [List.mem_cons,ih,or_left_comm]

theorem Split.nodup {T U R : List J} (h : Split T U R) (nd : T.Nodup) (nu : U.Nodup)
    (sep : ∀ v ∈ T, v ∉ U) : R.Nodup := by
  induction h with
  | nil => exact .nil
  | left v s ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih tail nu (fun _ m => sep _ (List.mem_cons_of_mem _ m))⟩
    exact fun m => ((s.mem v).mp m).elim out (sep v List.mem_cons_self)
  | right v s ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nu
    refine List.nodup_cons.mpr ⟨?_,ih nd tail (fun _ m n => sep _ m (List.mem_cons_of_mem _ n))⟩
    exact fun m => ((s.mem v).mp m).elim (fun n => sep v n List.mem_cons_self) out

/-- 保留左侧全部位置，右侧再选任意子表，仍在原表中选出相应位置。 -/
theorem Split.thin {T U R W : List J} (h : Split T U R) (m : W.Sublist U) :
    ∃ K, K.Sublist R ∧ Split T W K := by
  induction h generalizing W with
  | nil =>
    cases m
    exact ⟨[],.slnil,.nil⟩
  | left v _ ih =>
    obtain ⟨K,k,s⟩ := ih m
    exact ⟨v :: K,.cons_cons _ k,.left v s⟩
  | right v _ ih =>
    cases m with
    | cons _ sub =>
      obtain ⟨K,k,s⟩ := ih sub
      exact ⟨K,.cons _ k,s⟩
    | cons_cons _ sub =>
      obtain ⟨K,k,s⟩ := ih sub
      exact ⟨v :: K,.cons_cons _ k,.right v s⟩

theorem Split.zip {T U : List (Event I)} {ys : List I}
    (h : Split T U L) (a : Fits T xs) (b : Fits U ys) :
    ∃ zs, Split xs ys zs ∧ Fits L zs := by
  induction h generalizing xs ys with
  | nil =>
    cases a
    cases b
    exact ⟨[],.nil,.nil⟩
  | left _ _ ih =>
    cases a with
    | cons n tail =>
      obtain ⟨zs,s,f⟩ := ih tail b
      exact ⟨_ :: zs,.left _ s,.cons n f⟩
  | right _ _ ih =>
    cases b with
    | cons n tail =>
      obtain ⟨zs,s,f⟩ := ih a tail
      exact ⟨_ :: zs,.right _ s,.cons n f⟩

/-! ## 紧子表与严格余量 -/

theorem count_union_right (ids : List I) (P Q : I → Prop) :
    Sieve.count ids (fun x => P x ∨ Q x) =
      Sieve.count ids P + Sieve.count (Sieve.restrictTo ids (fun x => ¬ P x)) Q := by
  let D := fun x => ¬ P x ∧ Q x
  have eq := Sieve.count_union ids P D
  have zero : Sieve.count (Sieve.restrictTo ids P) D = 0 :=
    Sieve.count_none (fun _ m d => d.1 (mem_restrict.mp m).2)
  rw [zero,Nat.add_zero] at eq
  rw [Sieve.count_restrict,← eq]
  apply Sieve.count_congr
  intro x _
  by_cases p : P x <;> simp [D,p]

theorem count_drop (nd : ids.Nodup) (x : I) (P : I → Prop) :
    Sieve.count ids P ≤
      1 + Sieve.count (Sieve.restrictTo ids (fun i => i ≠ x)) P := by
  have one : Sieve.count ids (fun i => i = x) ≤ [x].length := by
    apply (nd.sublist List.filter_sublist).length_le_of_subset
    exact fun _ m => List.mem_singleton.mpr (mem_restrict.mp m).2
  have extend : Sieve.count ids P ≤ Sieve.count ids (fun i => i = x ∨ P i) := by
    apply (nd.sublist List.filter_sublist).length_le_of_subset
    intro i m
    obtain ⟨n,p⟩ := mem_restrict.mp m
    exact mem_restrict.mpr ⟨n,.inr p⟩
  rw [count_union_right ids (fun i => i = x) P] at extend
  exact Nat.le_trans extend (Nat.add_le_add_right one _)

theorem Split.used {T U : List (Event I)} (h : Split T U L) (x : I) :
    Used x L ↔ Used x T ∨ Used x U := by
  constructor
  · rintro ⟨E,m,n⟩
    rcases (h.mem E).mp m with a|b
    · exact .inl ⟨E,a,n⟩
    · exact .inr ⟨E,b,n⟩
  · rintro (⟨E,m,n⟩|⟨E,m,n⟩)
    · exact ⟨E,(h.mem E).mpr (.inl m),n⟩
    · exact ⟨E,(h.mem E).mpr (.inr m),n⟩

theorem tight_complement {T U : List (Event I)} (s : Split T U L)
    (h : Hall ids L) (tight : T.length = Sieve.count ids (fun x => Used x T)) :
    Hall (Sieve.restrictTo ids (fun x => ¬ Used x T)) U := by
  intro M m
  obtain ⟨K,sub,split⟩ := s.thin m
  have bound := h K sub
  rw [split.length,Sieve.count_congr (fun x _ => split.used x),
      count_union_right ids (fun x => Used x T) (fun x => Used x M),← tight] at bound
  exact Nat.le_of_add_le_add_left bound

theorem tight_merge {T U : List (Event I)} (s : Split T U L)
    (a : Matched ids T) (b : Matched (Sieve.restrictTo ids (fun x => ¬ Used x T)) U) :
    Matched ids L := by
  obtain ⟨xs,nd,sub,f⟩ := a
  obtain ⟨ys,nu,su,g⟩ := b
  obtain ⟨zs,joined,fit⟩ := s.zip f g
  have sep : ∀ x ∈ xs, x ∉ ys := fun _ m n => (mem_restrict.mp (su n)).2 (f.used m)
  refine ⟨zs,joined.nodup nd nu sep,?_,fit⟩
  intro x m
  exact ((joined.mem x).mp m).elim (fun n => sub n) (fun n => (mem_restrict.mp (su n)).1)

theorem one_choice {E : Event I} (h : Hall ids (E :: L)) :
    ∃ x ∈ ids, ¬ Free x E := by
  have pos := h [E] (List.singleton_sublist.mpr List.mem_cons_self)
  apply Classical.byContradiction
  intro none
  have zero : Sieve.count ids (fun x => Used x [E]) = 0 := by
    apply Sieve.count_none
    rintro x m ⟨F,n,limited⟩
    obtain rfl := List.mem_singleton.mp n
    exact none ⟨x,m,limited⟩
  rw [zero] at pos
  exact Nat.not_succ_le_zero _ pos

theorem fresh_cons {E : Event I} {x : I} (m : x ∈ ids) (limited : ¬ Free x E)
    (tail : Matched (Sieve.restrictTo ids (fun i => i ≠ x)) L) :
    Matched ids (E :: L) := by
  obtain ⟨xs,nd,sub,f⟩ := tail
  have out : x ∉ xs := fun n => (mem_restrict.mp (sub n)).2 rfl
  exact ⟨x :: xs,List.nodup_cons.mpr ⟨out,nd⟩,
    List.cons_subset.mpr ⟨m,fun _ n => (mem_restrict.mp (sub n)).1⟩,.cons limited f⟩

/-- Hall 的有限婚配定理。若非空真子表用满邻位，就将它和其余位置分开。
    否则给首项任选一个受限坐标，余表在删去该坐标后仍满足 Hall 条件。 -/
theorem matched_of_hall {ids : List I} {L : List (Event I)}
    (nd : ids.Nodup) (h : Hall ids L) : Matched ids L := by
  by_cases tight : ∃ T : List (Event I), T.Sublist L ∧ 0 < T.length ∧ T.length < L.length ∧
      T.length = Sieve.count ids (fun x => Used x T)
  · obtain ⟨T,sub,pos,small,eq⟩ := tight
    obtain ⟨U,s⟩ := split_of_sublist sub
    have less : U.length < L.length := by rw [s.length]; omega
    have left : Hall ids T := fun M m => h M (m.trans sub)
    have right := tight_complement s h eq
    exact tight_merge s (matched_of_hall nd left)
      (matched_of_hall (nd.sublist List.filter_sublist) right)
  cases L with
  | nil => exact ⟨[],.nil,by simp,.nil⟩
  | cons E L =>
    obtain ⟨x,m,nf⟩ := one_choice h
    have tail : Hall (Sieve.restrictTo ids (fun i => i ≠ x)) L := by
      intro M sub
      by_cases pos : 0 < M.length
      · have small : M.length < (E :: L).length := Nat.lt_succ_of_le sub.length_le
        have strict := Nat.lt_of_le_of_ne (h M (.cons E sub))
          (fun eq => tight ⟨M,.cons E sub,pos,small,eq⟩)
        have drop := count_drop nd x (fun i => Used i M)
        omega
      · omega
    exact fresh_cons m nf (matched_of_hall (nd.sublist List.filter_sublist) tail)
termination_by L.length
decreasing_by all_goals simp_all only [List.length_cons] <;> omega

theorem matched_iff_hall (nd : ids.Nodup) : Matched ids L ↔ Hall ids L :=
  ⟨hall_of_matched,matched_of_hall nd⟩

theorem exit_of_hall (nd : ids.Nodup) (h : Hall ids L) : Exit L :=
  exit_of_matched (matched_of_hall nd h)

theorem shortage_of_no_exit (nd : ids.Nodup) (bad : ¬ Exit L) :
    ∃ M : List (Event I), M.Sublist L ∧ Sieve.count ids (fun x => Used x M) < M.length := by
  apply Classical.byContradiction
  intro none
  apply bad
  apply exit_of_hall nd
  exact fun M m => Nat.le_of_not_lt (fun lt => none ⟨M,m,lt⟩)

/-! ## 不可冗余阻挡族的严格计数界

设原表已没有出口，且每种事件都拥有一份私有赋值。对任意真子表 M，
如果补表 U 能匹配到 M 没有限制的开关，就能从 U 的一个私有赋值出发，
先保证 M 不发生，再仅修改 M 没有限制的开关，使 U 也不发生。
因此这样的匹配不存在。利用 Hall 定理将补表中缺少开关的部分并入 M，
反复扩大，直至得到原表的严格计数界。
-/

theorem no_outer_match {U : List (Event I)} (s : Split M U L)
    (pos : 0 < U.length) (ir : Irredundant L) (bad : ¬ Exit L) :
    ¬ Matched (Sieve.restrictTo ids (fun x => ¬ Used x M)) U := by
  rintro ⟨ys,nd,sub,f⟩
  obtain ⟨x,m⟩ := List.exists_mem_of_length_pos (f.length ▸ pos)
  obtain ⟨E,n,nf⟩ := f.used m
  have out : E ∉ M := fun mm => (mem_restrict.mp (sub m)).2 ⟨E,mm,nf⟩
  obtain ⟨σ,w⟩ := ir E ((s.mem E).mpr (.inr n))
  obtain ⟨τ,safe,other⟩ := f.avoid nd σ
  apply bad
  refine ⟨τ,?_⟩
  intro F mem hit
  rcases (s.mem F).mp mem with left|right
  · have before : Fires F σ := by
      intro i
      by_cases on : i ∈ ys
      · have free : Free i F := Classical.byContradiction
          (fun no => (mem_restrict.mp (sub on)).2 ⟨F,left,no⟩)
        exact free _
      · rw [← other i on]
        exact hit i
    exact out (w.2 F mem before ▸ left)
  · exact safe F right hit

theorem grow (nd : ids.Nodup) (ir : Irredundant L) (bad : ¬ Exit L)
    (sub : M.Sublist L) (small : M.length < L.length) :
    ∃ K : List (Event I), K.Sublist L ∧ M.length < K.length ∧
      M.length + Sieve.count ids (fun x => Used x K) <
        K.length + Sieve.count ids (fun x => Used x M) := by
  obtain ⟨U,s⟩ := split_of_sublist sub
  have pos : 0 < U.length := by rw [s.length] at small; omega
  let avail := Sieve.restrictTo ids (fun x => ¬ Used x M)
  have nu : avail.Nodup := nd.sublist List.filter_sublist
  have lack : ¬ Hall avail U := fun h => no_outer_match s pos ir bad (matched_of_hall nu h)
  obtain ⟨W,fail⟩ := not_forall.mp lack
  have m : W.Sublist U := Classical.byContradiction
    (fun no => fail (fun yes => False.elim (no yes)))
  have lt : Sieve.count avail (fun x => Used x W) < W.length :=
    Nat.lt_of_not_ge (fun le => fail (fun _ => le))
  obtain ⟨K,k,split⟩ := s.thin m
  refine ⟨K,k,by rw [split.length]; omega,?_⟩
  rw [split.length,Sieve.count_congr (fun x _ => split.used x),
    count_union_right ids (fun x => Used x M) (fun x => Used x W)]
  unfold avail at lt
  omega

/-- 原表的“事件数减受限位数”严格大于任意真子表的同一差值。
    使用交叉相加以保留可能为负的差值。 -/
theorem strict_deficiency (nd : ids.Nodup) (ir : Irredundant L) (bad : ¬ Exit L)
    {M : List (Event I)} (sub : M.Sublist L) (small : M.length < L.length) :
    M.length + Sieve.count ids (fun x => Used x L) <
      L.length + Sieve.count ids (fun x => Used x M) := by
  obtain ⟨K,k,more,gain⟩ := grow nd ir bad sub small
  by_cases less : K.length < L.length
  · have step := strict_deficiency nd ir bad k less
    omega
  · obtain rfl := k.eq_of_length_le (Nat.le_of_not_lt less)
    exact gain
termination_by L.length - M.length
decreasing_by omega

/-- Tarsi 引理。若 ids 包含全部受限位，左侧就是实际使用的不同坐标数。 -/
theorem tarsi (nd : ids.Nodup) (ir : Irredundant L) (bad : ¬ Exit L) :
    Sieve.count ids (fun x => Used x L) < L.length := by
  have pos : 0 < L.length := by
    apply Classical.byContradiction
    intro no
    have empty := List.eq_nil_of_length_eq_zero (show L.length = 0 by omega)
    exact bad ⟨fun _ => false,by simp [empty,Avoids]⟩
  have gain := strict_deficiency nd ir bad (List.nil_sublist L) pos
  have zero : Sieve.count ids (fun x => Used x []) = 0 :=
    Sieve.count_none (by simp [Used])
  simpa [zero] using gain

theorem select_unique (R : List J) (P : J → Prop) :
    ∃ K : List J, K.Sublist R ∧ K.Nodup ∧ ∀ x, x ∈ K ↔ x ∈ R ∧ P x := by
  induction R with
  | nil => exact ⟨[],.slnil,.nil,by simp⟩
  | cons a R ih =>
    obtain ⟨K,sub,nd,mem⟩ := ih
    by_cases add : P a ∧ a ∉ K
    · refine ⟨a :: K,.cons_cons _ sub,List.nodup_cons.mpr ⟨add.2,nd⟩,?_⟩
      intro x
      by_cases eq : x = a <;> simp [eq,add.1,mem]
    · refine ⟨K,.cons _ sub,nd,?_⟩
      intro x
      by_cases eq : x = a
      · subst x
        exact ⟨fun m => ⟨List.mem_cons_self,((mem a).mp m).2⟩,
          fun h => Classical.byContradiction (fun n => add ⟨h.2,n⟩)⟩
      · simp [eq,mem]

/-- 不依靠同一事件的重复计数。抽出的子表无重复，仍无出口，且满足严格界。 -/
theorem tarsi_core (nd : ids.Nodup) (bad : ¬ Exit L) :
    ∃ M : List (Event I), M.Sublist L ∧ M.Nodup ∧ ¬ Exit M ∧ Irredundant M ∧
      Sieve.count ids (fun x => Used x M) < M.length := by
  obtain ⟨T,sub,no,ir⟩ := irredundant_of_no_exit bad
  obtain ⟨M,m,unique,mem⟩ := select_unique L (fun E => E ∈ T)
  have still : ¬ Exit M := by
    rintro ⟨σ,h⟩
    exact no ⟨σ,fun E n => h E ((mem E).mpr ⟨sub n,n⟩)⟩
  have privateM : Irredundant M := by
    intro E n
    obtain ⟨σ,w⟩ := ir E ((mem E).mp n).2
    exact ⟨σ,w.1,fun F k => w.2 F ((mem F).mp k).2⟩
  exact ⟨M,m,unique,still,privateM,tarsi nd privateM still⟩

/-- 若只要求出口，就只需核查无重复且每条都有私有见证的子表。
    这些条件都由事件自身及各自的赋值见证给出。 -/
theorem exit_of_private_hall (nd : ids.Nodup)
    (h : ∀ M : List (Event I), M.Sublist L → M.Nodup → Irredundant M →
      M.length ≤ Sieve.count ids (fun x => Used x M)) : Exit L := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨M,sub,unique,_,ir,short⟩ := tarsi_core nd bad
  exact Nat.not_le_of_lt short (h M sub unique ir)

theorem exit_of_nodup_hall (nd : ids.Nodup)
    (h : ∀ M : List (Event I), M.Sublist L → M.Nodup →
      M.length ≤ Sieve.count ids (fun x => Used x M)) : Exit L :=
  exit_of_private_hall nd (fun M sub unique _ => h M sub unique)

end Xinghan.Clauses
