import Std

/-!
# 在一组自由位上寻找同时保向的起点

冻结其余位，仅比较同一切片内相差一位的实际输入。若某个输出位随输入位改变，
用这次变化前的输入值和输出值标记一条有向边。两值相等表示正影响，否则为负。
允许不同边取不同的输入对，因此这里用的是切片上所有实际影响的并。

消去一位时，新的每条影响边都能还原为一条原边或经消去位的两条原边。
无负闭路时，每次消去都可回填，最终同时满足所有保向等式。
-/

namespace Xinghan.ReturnOrder

open Classical

variable {I : Type} {L M : List I} {F : (I → Bool) → I → Bool}
  {a x y : I → Bool} {i j k : I} {b d e : Bool}

def Frozen (L : List I) (a x : I → Bool) : Prop :=
  ∀ i, i ∉ L → x i = a i

def Influence (L : List I) (F : (I → Bool) → I → Bool) (a : I → Bool)
    (i : I) (b : Bool) (j : I) (d : Bool) : Prop :=
  i ∈ L ∧ j ∈ L ∧ ∃ x y, Frozen L a x ∧ Frozen L a y ∧
    (∀ k, k ≠ i → x k = y k) ∧ x i = b ∧ x i ≠ y i ∧
    F x j = d ∧ F x j ≠ F y j

/-- 沿途首尾布尔值相接。负闭路回到同一坐标，却得到相反的布尔值。 -/
inductive Walk (L : List I) (F : (I → Bool) → I → Bool) (a : I → Bool) :
    I → Bool → I → Bool → Prop where
  | edge {i j : I} {b d : Bool} : Influence L F a i b j d → Walk L F a i b j d
  | join {i j k : I} {b d e : Bool} : Walk L F a i b j d → Walk L F a j d k e → Walk L F a i b k e

def NoNegative (L : List I) (F : (I → Bool) → I → Bool) (a : I → Bool) : Prop :=
  ∀ i ∈ L, ∀ b, ¬ Walk L F a i b i (!b)

theorem Frozen.subset (h : Frozen L a x) (sub : L ⊆ M) : Frozen M a x :=
  fun j outside => h j (fun mem => outside (sub mem))

theorem Walk.enlarge (h : Walk L F a i b j d) (sub : L ⊆ M) :
    Walk M F a i b j d := by
  induction h with
  | edge h =>
    obtain ⟨mi,mj,x,y,hx,hy,rest⟩ := h
    exact .edge ⟨sub mi,sub mj,x,y,hx.subset sub,hy.subset sub,rest⟩
  | join _ _ ih jk => exact .join ih jk

theorem NoNegative.subset (good : NoNegative M F a) (sub : L ⊆ M) :
    NoNegative L F a :=
  fun i mi b h => good i (sub mi) b (h.enlarge sub)

noncomputable def set (i : I) (b : Bool) (x : I → Bool) : I → Bool :=
  fun j => if j = i then b else x j

theorem set_at (i : I) (b : Bool) (x : I → Bool) : set i b x i = b := by simp [set]

theorem set_off (b : Bool) (x : I → Bool) (ne : j ≠ i) : set i b x j = x j :=
  ite_eq_right ne

theorem Frozen.set (h : Frozen L a x) (i : I) (b : Bool) :
    Frozen (i :: L) a (ReturnOrder.set i b x) := by
  intro j outside
  obtain ⟨ne,off⟩ := not_or.mp (mt List.mem_cons.mpr outside)
  exact (set_off b x ne).trans (h _ off)

/-- 冻住其余输入，把 i 设为假。读到的第 i 个输出就是回填值。 -/
noncomputable def fill (F : (I → Bool) → I → Bool) (i : I) (x : I → Bool) :=
  set i (F (set i false x) i) x

noncomputable def reduced (F : (I → Bool) → I → Bool) (i : I) (x : I → Bool) :=
  F (fill F i x)

theorem fill_satisfies (good : NoNegative (i :: L) F a) (hx : Frozen L a x) :
    F (fill F i x) i = fill F i x i := by
  unfold fill
  cases h : F (set i false x) i with
  | false => exact h.trans (set_at _ _ _).symm
  | true =>
    rw [set_at]
    apply byContradiction
    intro ne
    exact good i List.mem_cons_self false (.edge ⟨List.mem_cons_self, List.mem_cons_self,
      set i false x,set i true x,hx.set _ _,hx.set _ _,
      fun _ e => (set_off _ _ e).trans (set_off _ _ e).symm, set_at _ _ _,
      by simp [set_at],h,fun eq => ne (eq.symm.trans h)⟩)

theorem Influence.restore (fresh : i ∉ L) (step : Influence L (reduced F i) a j b k d) :
    Walk (i :: L) F a j b k d := by
  obtain ⟨mj,mk,x,y,hx,hy,same,bx,change,out,diff⟩ := step
  have ji : j ≠ i := fun eq => fresh (eq ▸ mj)
  let u := F (set i false x) i
  let v := F (set i false y) i
  change F (set i u x) k = d at out
  change F (set i u x) k ≠ F (set i v y) k at diff
  have shift (t : Bool) (p : I) (ne : p ≠ j) : set i t x p = set i t y p := by
    by_cases ep : p = i
    · subst p
      rw [set_at,set_at]
    · rw [set_off _ _ ep,set_off _ _ ep,same p ne]
  have from_j (t : Bool) (q : I) (mq : q ∈ i :: L)
      (h : F (set i t x) q ≠ F (set i t y) q) :
      Walk (i :: L) F a j b q (F (set i t x) q) := by
    exact .edge ⟨List.mem_cons_of_mem _ mj,mq,_,_,hx.set i t,hy.set i t,shift t,
      (set_off _ _ ji).trans bx,by rwa [set_off _ _ ji,set_off _ _ ji],rfl,h⟩
  by_cases eq : F (set i u x) k = F (set i u y) k
  · have uv : u ≠ v := by
      intro e
      exact diff (eq.trans (congrArg (fun t => F (set i t y) k) e))
    refine .join (from_j false i List.mem_cons_self uv) (.edge ⟨List.mem_cons_self,
      List.mem_cons_of_mem _ mk,_,_,hy.set i u,hy.set i v,?_,set_at _ _ _,?_,
      eq.symm.trans out,fun h => diff (eq.trans h)⟩)
    · intro p ne
      rw [set_off _ _ ne,set_off _ _ ne]
    · rwa [set_at,set_at]
  · rw [← out]
    exact from_j u k (List.mem_cons_of_mem _ mk) eq

theorem Walk.restore (fresh : i ∉ L) (path : Walk L (reduced F i) a j b k d) :
    Walk (i :: L) F a j b k d := by
  induction path with
  | edge h => exact h.restore fresh
  | join _ _ left right => exact .join left right

theorem NoNegative.reduce (good : NoNegative (i :: L) F a) (fresh : i ∉ L) :
    NoNegative L (reduced F i) a :=
  fun j mj b h => good j (List.mem_cons_of_mem _ mj) b (h.restore fresh)

/-- 在指定切片内同时满足 L 中全部等式。表外位不要求自洽，直接保持 a。 -/
theorem fixed (L : List I) (F : (I → Bool) → I → Bool) (a : I → Bool)
    (good : NoNegative L F a) : ∃ x, Frozen L a x ∧ ∀ i ∈ L, F x i = x i := by
  induction L generalizing F with
  | nil => exact ⟨a,fun _ _ => rfl,by simp⟩
  | cons i L ih =>
    by_cases mem : i ∈ L
    · obtain ⟨x,hx,ok⟩ := ih F (good.subset (List.subset_cons_of_subset i (fun _ h => h)))
      refine ⟨x,hx.subset (List.subset_cons_of_subset i (fun _ h => h)),?_⟩
      intro j mj
      rcases List.mem_cons.mp mj with rfl|inL
      · exact ok j mem
      · exact ok j inL
    · obtain ⟨x,hx,ok⟩ := ih _ (good.reduce mem)
      refine ⟨fill F i x,hx.set _ _,?_⟩
      intro j mj
      rcases List.mem_cons.mp mj with rfl|inL
      · exact fill_satisfies good hx
      · have ne : j ≠ i := fun eq => mem (eq ▸ inL)
        exact (ok j inL).trans (set_off _ _ ne).symm

theorem negative (L : List I) (F : (I → Bool) → I → Bool) (a : I → Bool)
    (bad : ∀ x, Frozen L a x → ¬ ∀ i ∈ L, F x i = x i) :
    ∃ i ∈ L, ∃ b, Walk L F a i b i (!b) := by
  apply byContradiction
  intro no
  obtain ⟨x,hx,ok⟩ := fixed L F a (fun i mi b h => no ⟨i,mi,b,h⟩)
  exact bad x hx ok


/-- 给每位任选层号和一个方向。跨层影响只许向上，同层影响在改向后应为正。 -/
def Ranked (L : List I) (F : (I → Bool) → I → Bool) (a : I → Bool)
    (rank : I → Nat) (phase : I → Bool) : Prop :=
  ∀ i b j d, Influence L F a i b j d →
    rank i < rank j ∨ (rank i = rank j ∧ (b ^^ phase i) = (d ^^ phase j))

theorem Walk.ranked {rank : I → Nat} {phase : I → Bool}
    (ok : Ranked L F a rank phase) (h : Walk L F a i b j d) :
    rank i < rank j ∨ (rank i = rank j ∧ (b ^^ phase i) = (d ^^ phase j)) := by
  induction h with
  | edge h => exact ok _ _ _ _ h
  | join _ _ left right =>
    rcases left with h|⟨h,s⟩ <;> rcases right with r|⟨r,t⟩
    · exact .inl (Nat.lt_trans h r)
    · exact .inl (r ▸ h)
    · exact .inl (h.symm ▸ r)
    · exact .inr ⟨h.trans r,s.trans t⟩

theorem Ranked.no_negative {rank : I → Nat} {phase : I → Bool}
    (ok : Ranked L F a rank phase) : NoNegative L F a := by
  intro i _ b h
  have eq := ((h.ranked ok).resolve_left (Nat.lt_irrefl _)).2
  cases b <;> cases e : phase i <;> simp [e] at eq

theorem Influence.flip (h : Influence L F a i b j d) :
    Influence L F a i (!b) j (!d) := by
  obtain ⟨mi,mj,x,y,hx,hy,off,rfl,ch,rfl,di⟩ := h
  have alt {p q : Bool} (ne : p ≠ q) : q = !p := by cases p <;> cases q <;> simp_all
  exact ⟨mi,mj,y,x,hy,hx,fun k e => (off k e).symm,alt ch,Ne.symm ch,alt di,Ne.symm di⟩

theorem Walk.flip (h : Walk L F a i b j d) : Walk L F a i (!b) j (!d) := by
  induction h with
  | edge h => exact .edge h.flip
  | join _ _ left right => exact .join left right

theorem Walk.start (h : Walk L F a i b j d) : i ∈ L := by
  induction h with
  | edge h => exact h.1
  | join _ _ left _ => exact left

def Trace (L : List I) (F : (I → Bool) → I → Bool) (a : I → Bool)
    (i : I) (b : Bool) (j : I) (d : Bool) : Prop :=
  (i = j ∧ b = d) ∨ Walk L F a i b j d

theorem Trace.trans (h : Trace L F a i b j d) (g : Trace L F a j d k e) :
    Trace L F a i b k e := by
  rcases h with ⟨rfl,rfl⟩|h
  · exact g
  rcases g with ⟨rfl,rfl⟩|g
  · exact .inr h
  · exact .inr (.join h g)

theorem Trace.flip (h : Trace L F a i b j d) : Trace L F a i (!b) j (!d) :=
  h.imp (fun e => ⟨e.1,congrArg Bool.not e.2⟩) Walk.flip

theorem Trace.loop (h : Trace L F a i b i d) (ok : NoNegative L F a) : b = d := by
  rcases h with p|h
  · exact p.2
  · apply byContradiction
    intro ne
    have eq : d = !b := by cases d <;> cases b <;> simp_all
    exact ok i h.start b (eq ▸ h)

def Leads (L : List I) (F : (I → Bool) → I → Bool) (a : I → Bool)
    (i j : I) : Prop := ∃ d, Trace L F a i false j d

theorem Leads.refl (i : I) : Leads L F a i i := ⟨false,.inl ⟨rfl,rfl⟩⟩

theorem Leads.start (h : Leads L F a i j) (v : Bool) : ∃ d, Trace L F a i v j d := by
  cases v with
  | false => exact h
  | true =>
    obtain ⟨d,p⟩ := h
    exact ⟨!d,p.flip⟩

theorem Leads.trans (h : Leads L F a i j) (g : Leads L F a j k) :
    Leads L F a i k := by
  obtain ⟨v,p⟩ := h
  obtain ⟨w,q⟩ := g.start v
  exact ⟨w,p.trans q⟩

theorem Trace.unique (ok : NoNegative L F a) (back : Leads L F a j i)
    (h : Trace L F a i b j d) (g : Trace L F a i b j e) : d = e := by
  obtain ⟨f,r⟩ := back.start d
  have eq := (h.trans r).loop ok
  apply byContradiction
  intro ne
  have alt : e = !d := by cases d <;> cases e <;> simp_all
  rw [alt] at g
  have eq' := (g.trans r.flip).loop ok
  have clash := eq.symm.trans eq'
  cases f <;> contradiction


def Cluster (L : List I) (F : (I → Bool) → I → Bool) (a : I → Bool)
    (i j : I) := Leads L F a i j ∧ Leads L F a j i

theorem Cluster.nonempty (L : List I) (F : (I → Bool) → I → Bool)
    (a : I → Bool) (i : I) : ∃ j, Cluster L F a i j :=
  ⟨i,Leads.refl _,Leads.refl _⟩

noncomputable def leader (L : List I) (F : (I → Bool) → I → Bool)
    (a : I → Bool) (i : I) := choose (Cluster.nonempty L F a i)

theorem Cluster.common (h : Cluster L F a i j) : leader L F a i = leader L F a j := by
  have eq : Cluster L F a i = Cluster L F a j := by
    funext k
    apply propext
    exact ⟨fun u => ⟨h.2.trans u.1,u.2.trans h.1⟩,
           fun u => ⟨h.1.trans u.1,u.2.trans h.2⟩⟩
  unfold leader
  congr 1

noncomputable def orientation (L : List I) (F : (I → Bool) → I → Bool)
    (a : I → Bool) (i : I) := choose (choose_spec (Cluster.nonempty L F a i)).2

theorem from_leader (L : List I) (F : (I → Bool) → I → Bool)
    (a : I → Bool) (i : I) :
    Trace L F a (leader L F a i) false i (orientation L F a i) :=
  choose_spec (choose_spec (Cluster.nonempty L F a i)).2

theorem Cluster.phase (ok : NoNegative L F a) (h : Cluster L F a i j)
    (step : Influence L F a i b j d) :
    (b ^^ orientation L F a i) = (d ^^ orientation L F a j) := by
  have hi := from_leader L F a i
  rw [h.common] at hi
  have hj := from_leader L F a j
  have back : Leads L F a j (leader L F a j) :=
    (choose_spec (Cluster.nonempty L F a j)).1
  by_cases eq : orientation L F a i = b
  · rw [eq] at hi
    have out : d = _ := Trace.unique ok back (hi.trans (.inr (.edge step))) hj
    simp [eq,out]
  · have rev : orientation L F a i = !b := by
      cases h : orientation L F a i <;> cases b <;> simp_all
    rw [rev] at hi
    have out : (!d) = _ := Trace.unique ok back (hi.trans (.inr (.edge step.flip))) hj
    rw [rev,← out]
    cases b <;> cases d <;> rfl

noncomputable def level (L : List I) (F : (I → Bool) → I → Bool)
    (a : I → Bool) (i : I) :=
  (L.filter (fun k => decide (Leads L F a k i))).length

theorem Leads.levels (h : Leads L F a i j) (mj : j ∈ L) :
    level L F a i < level L F a j ∨
      (level L F a i = level L F a j ∧ Leads L F a j i) := by
  let P := fun k => decide (Leads L F a k i)
  let Q := fun k => decide (Leads L F a k j)
  have inc (k) (hk : P k = true) : Q k = true :=
    decide_eq_true ((of_decide_eq_true hk : Leads L F a k i).trans h)
  have comp (T : List I) :
      (T.filter P).length ≤ (T.filter Q).length ∧
      ((T.filter P).length = (T.filter Q).length → ∀ k ∈ T, Q k = true → P k = true) := by
    induction T with
    | nil => simp
    | cons k T ih =>
      have rule := inc k
      simp only [List.filter_cons,List.mem_cons]
      cases hp : P k <;> cases hq : Q k <;> simp [hp,hq] at rule ⊢
      · exact ih
      · exact ⟨by omega,fun eq => by omega⟩
      · exact ih
  rcases Nat.lt_or_eq_of_le (comp L).1 with ne|eq
  · exact .inl ne
  · exact .inr ⟨eq,of_decide_eq_true
      ((comp L).2 eq j mj (decide_eq_true (Leads.refl j)))⟩


/-- 无负闭路恰好可以用两个逐点标签认证。层号为能到达该点的表内位数，
方向由所在强连通分量中任选的同一代表到该点的符号决定。 -/
theorem ranked_iff (L : List I) (F : (I → Bool) → I → Bool) (a : I → Bool) :
    NoNegative L F a ↔ ∃ rank phase, Ranked L F a rank phase := by
  constructor
  · intro good
    refine ⟨level L F a,orientation L F a,?_⟩
    intro i b j d h
    have ij : Leads L F a i j := by
      cases b
      · exact ⟨d,.inr (.edge h)⟩
      · exact ⟨!d,.inr (.edge h.flip)⟩
    rcases ij.levels h.2.1 with lt | ⟨eq,ji⟩
    · exact .inl lt
    · exact .inr ⟨eq,Cluster.phase good ⟨ij,ji⟩ h⟩
  · rintro ⟨_,_,ok⟩
    exact ok.no_negative

theorem Ranked.fixed {rank : I → Nat} {phase : I → Bool} (ok : Ranked L F a rank phase) :
    ∃ x, Frozen L a x ∧ ∀ i ∈ L, F x i = x i :=
  ReturnOrder.fixed L F a ok.no_negative

/-- 任意分层与定向都必须留下一个具体反例，由相差一位的两个输入见证。 -/
theorem bad_edge (L : List I) (F : (I → Bool) → I → Bool) (a : I → Bool)
    (bad : ∀ x, Frozen L a x → ¬ ∀ i ∈ L, F x i = x i)
    (rank : I → Nat) (phase : I → Bool) :
    ∃ i b j d, Influence L F a i b j d ∧
      (rank j < rank i ∨ (rank i = rank j ∧ (b ^^ phase i) ≠ (d ^^ phase j))) := by
  apply byContradiction
  intro no
  have ok : Ranked L F a rank phase := by
    intro i b j d h
    have ne : ¬ rank j < rank i := fun lt => no ⟨i,b,j,d,h,.inl lt⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_gt ne) with lt|eq
    · exact .inl lt
    · exact .inr ⟨eq,byContradiction (fun neq => no ⟨i,b,j,d,h,.inr ⟨eq,neq⟩⟩)⟩
  obtain ⟨x,hx,eq⟩ := ok.fixed
  exact bad x hx eq

end Xinghan.ReturnOrder
