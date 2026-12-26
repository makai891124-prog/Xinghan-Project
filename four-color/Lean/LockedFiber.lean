import Transport
import Cuts
import Double

/-!
# 固定有名五边界的全部内部实现都受阻

图由无弦五圈 p q r s t 和内三角 x y z 构成，圈的另一侧再接新中心。
给定 A B A C D，z 被迫为 B，x、y 必须分占 C、D，但任选一种次序都可。
因此固定边界下所有实现都具备六对阻挡路。改变边界以后，仍可补色。
-/

namespace Xinghan.LockedFiber

open Xinghan.Kempe (Color Adj Link Walk Two Proper Distinct switchAt adjoin insertColor)

inductive V where
  | p | q | r | s | t | x | y | z
  deriving DecidableEq

open V

def vertices : List V := [p,q,r,s,t,x,y,z]
def rim (i : V) : Prop := i ∈ [p,q,r,s,t]
def ring : List (V × V) := [(p,q),(q,r),(r,s),(s,t),(t,p)]
def edges : List (V × V) := ring ++
  [(p,x),(q,x),(q,y),(r,y),(x,y),(x,z),(y,z),(z,p),(z,r),(z,s),(z,t)]

def E (i j : V) : Prop := (i,j) ∈ edges ∨ (j,i) ∈ edges

instance : DecidablePred rim := fun i => by unfold rim; infer_instance
instance : DecidableRel E := fun i j => by unfold E; infer_instance

theorem listed (i : V) : i ∈ vertices := by cases i <;> decide

theorem symm {i j : V} (e : E i j) : E j i := Or.symm e

theorem irr (i : V) : ¬ E i i := by
  have h : ∀ j ∈ vertices, ¬ E j j := by decide
  exact h i (listed i)

/-- 圈上两点相邻恰好是连续位置，未暗中插入任何弦。 -/
theorem chordless : ∀ i j, rim i → rim j →
    (E i j ↔ (i,j) ∈ ring ∨ (j,i) ∈ ring) := by
  intro i j hi hj
  have h : ∀ a ∈ [p,q,r,s,t], ∀ b ∈ [p,q,r,s,t],
      E a b ↔ (a,b) ∈ ring ∨ (b,a) ∈ ring := by decide
  exact h i hi j hj

theorem proper_by_edges (c : V → Color) (check : ∀ e ∈ edges, c e.1 ≠ c e.2) :
    Proper E c := by
  rintro i j (ij|ji)
  · exact check (i,j) ij
  · exact Ne.symm (check (j,i) ji)

def A : Color := (false,false)
def B : Color := (false,true)
def C : Color := (true,false)
def D : Color := (true,true)

def Pinned (c : V → Color) : Prop :=
  c p = A ∧ c q = B ∧ c r = A ∧ c s = C ∧ c t = D

def Fiber (c : V → Color) : Prop := Proper E c ∧ Pinned c

def first : V → Color
  | p | r => A
  | q | z => B
  | x | s => C
  | y | t => D

def second : V → Color
  | p | r => A
  | q | z => B
  | y | s => C
  | x | t => D

theorem first_ok : Fiber first :=
  ⟨proper_by_edges first (by decide), rfl,rfl,rfl,rfl,rfl⟩

theorem second_ok : Fiber second :=
  ⟨proper_by_edges second (by decide), rfl,rfl,rfl,rfl,rfl⟩

theorem different : first ≠ second := by
  intro eq
  have cd : C = D := congrFun eq x
  contradiction

variable {c : V → Color}

/-- 不固定四个色名的版本。没有对八点着色作枚举。 -/
theorem forced (hc : Proper E c) (same : c p = c r) (hd : Distinct c p q s t) :
    c z = c q ∧ ((c x = c s ∧ c y = c t) ∨ (c x = c t ∧ c y = c s)) := by
  have zq : c z = c q := by
    rcases hd.covers (c z) with a | b | d | e
    · exact (hc (x := z) (y := p) (by decide) a).elim
    · exact b
    · exact (hc (x := z) (y := s) (by decide) d).elim
    · exact (hc (x := z) (y := t) (by decide) e).elim
  have last (i) (np : c i ≠ c p) (nq : c i ≠ c q) :
      c i = c s ∨ c i = c t :=
    ((hd.covers (c i)).resolve_left np).resolve_left nq
  have ux := last x (hc (x := x) (y := p) (by decide)) (hc (x := x) (y := q) (by decide))
  have uy := last y (by rw [same]; exact hc (x := y) (y := r) (by decide))
    (hc (x := y) (y := q) (by decide))
  have xy := hc (x := x) (y := y) (by decide)
  refine ⟨zq,?_⟩
  rcases ux with u|u <;> rcases uy with k|k
  · exact (xy (u.trans k.symm)).elim
  · exact .inl ⟨u,k⟩
  · exact .inr ⟨u,k⟩
  · exact (xy (u.trans k.symm)).elim

theorem Pinned.distinct (h : Pinned c) : Distinct c p q s t := by
  obtain ⟨a,b,_,d,e⟩ := h
  constructor <;> simp only [a,b,d,e] <;> decide

theorem fixed_iff (c : V → Color) : Fiber c ↔ c = first ∨ c = second := by
  constructor
  · rintro ⟨hc,h⟩
    have hd := h.distinct
    obtain ⟨a,b,r',d,e⟩ := h
    obtain ⟨zq,alternatives⟩ := forced hc (a.trans r'.symm) hd
    rcases alternatives with ⟨u,k⟩ | ⟨u,k⟩
    · left
      funext i
      cases i <;> simp [first,a,b,r',d,e,u,k,zq]
    · right
      funext i
      cases i <;> simp [second,a,b,r',d,e,u,k,zq]
  · rintro (rfl|rfl)
    · exact first_ok
    · exact second_ok

/-- q 经内三角上具有目标色的那一点、z，走到 s 或 t。 -/
theorem through_triangle {i j : V} (qi : E q i) (iz : E i z) (zj : E z j)
    (zq : c z = c q) (ij : c i = c j) : Link E c (c q) (c j) q j := by
  have w : Link E c (c q) (c j) q q := .start (.inl rfl)
  exact ((w.step (.inl qi) (.inr ij)).step (.inl iz) (.inl zq)).step (.inl zj) (.inr rfl)

theorem two_routes (hc : Proper E c) (same : c p = c r) (hd : Distinct c p q s t) :
    Link E c (c q) (c s) q s ∧ Link E c (c q) (c t) q t := by
  obtain ⟨zq,alts⟩ := forced hc same hd
  rcases alts with ⟨xs,yt⟩ | ⟨xt,ys⟩
  · exact ⟨through_triangle (by decide) (by decide) (by decide) zq xs,
      through_triangle (by decide) (by decide) (by decide) zq yt⟩
  · exact ⟨through_triangle (by decide) (by decide) (by decide) zq ys,
      through_triangle (by decide) (by decide) (by decide) zq xt⟩

theorem six_for_pattern (hc : Proper E c) (same : c p = c r)
    (hd : Distinct c p q s t) : Cuts.Six E rim c := by
  have cycle : Kempe.Rim E p q r s t :=
    ⟨.inl (by decide),.inl (by decide),.inl (by decide),.inl (by decide),.inl (by decide)⟩
  obtain ⟨qs,qt⟩ := two_routes hc same hd
  have h : rim = Kempe.FiveN p q r s t := by
    funext i
    apply propext
    cases i <;> simp [rim,Kempe.FiveN,Kempe.FourN]
  intro a b ne
  rw [h]
  exact Kempe.five_all_blocked cycle hd same.symm qs qt ne

theorem all_blocked (h : Fiber c) : Cuts.Six E rim c :=
  six_for_pattern h.1 (h.2.1.trans h.2.2.2.1.symm) h.2.distinct

theorem none_free (h : Fiber c) : ¬ Kempe.CanFree E c rim := by
  rintro ⟨a,b,ne,ok⟩
  obtain ⟨i,j,mi,mj,ai,bj,w⟩ := all_blocked h a b ne
  exact (Kempe.free_iff_no_link ne).mp ok i j mi mj ai bj w

/-- 验证一个指定的分量与交换后的着色。既要可达，也要对两色邻点封闭。 -/
theorem component {a b : Color} {i : V} {d : V → Color} (us : List V)
    (seed : i ∈ us)
    (reach : ∀ j ∈ us, Link E c a b i j)
    (closed : ∀ j ∈ us, ∀ k ∈ vertices, E j k → c k = a ∨ c k = b → k ∈ us)
    (value : ∀ j ∈ vertices, (if j ∈ us then Kempe.flip a b (c j) else c j) = d j) :
    switchAt E c a b i = d := by
  have full : Kempe.Closed E c a b (fun j => j ∈ us) :=
    ⟨fun {j} hj => (reach j hj).ends,
     fun {j k} hj e hk => closed j hj k (listed k) (e.elim id symm) hk⟩
  funext j
  unfold switchAt
  rw [← value j (listed j)]
  split
  next h => exact Kempe.paint_in (reach j h)
  next h => exact Kempe.paint_out (fun path => h (full.follows seed path))

/-- 两种内部实现只需交换内三角形里的 x、y。 -/
theorem exchange_interior : switchAt E first C D x = second := by
  apply component [x,y]
  · decide
  · intro i hi
    have xx : Link E first C D x x := .start (.inl rfl)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · exact xx
    · exact xx.step (.inl (by decide)) (.inr rfl)
  · decide
  · decide

/-- 从 x=D、y=C 的实现出发，连续两步都只需交换单点。 -/
def middle (i : V) : Color := if i = p then C else second i
def finalColor (i : V) : Color := if i = r then D else middle i

theorem step_p : switchAt E second A C p = middle := by
  apply component [p]
  · decide
  · intro i hi
    rw [List.eq_of_mem_singleton hi]
    exact .start (.inl rfl)
  · decide
  · decide

theorem step_r : switchAt E middle A D r = finalColor := by
  apply component [r]
  · decide
  · intro i hi
    rw [List.eq_of_mem_singleton hi]
    exact .start (.inl rfl)
  · decide
  · decide

theorem filled : Proper (adjoin E rim) (insertColor finalColor A) := by
  apply Kempe.insert_iff.mpr
  exact ⟨proper_by_edges finalColor (by decide),
    show ∀ i ∈ [p,q,r,s,t], finalColor i ≠ A from by decide⟩

theorem escape_two :
    Proper (adjoin E rim) (insertColor (switchAt E (switchAt E second A C p) A D r) A) := by
  rw [step_p, step_r]
  exact filled

/-- 从另一个实现发出完全相同的指令。第一步多触及 x，第二步又把 x 收进来。 -/
def otherMiddle (i : V) : Color :=
  if i = p then C else if i = x then A else first i
def otherFinal (i : V) : Color :=
  if i = r ∨ i = x then D else if i = y then A else otherMiddle i

theorem step_px : switchAt E first A C p = otherMiddle := by
  apply component [p,x]
  · decide
  · intro i hi
    have start : Link E first A C p p := .start (.inl rfl)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · exact start
    · exact start.step (.inl (by decide)) (.inr rfl)
  · decide
  · decide

theorem step_ryx : switchAt E otherMiddle A D r = otherFinal := by
  apply component [r,y,x]
  · decide
  · intro i hi
    have start : Link E otherMiddle A D r r := .start (.inl rfl)
    have toY : Link E otherMiddle A D r y := start.step (.inl (by decide)) (.inr rfl)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact start
    · exact toY
    · exact toY.step (.inl (by decide)) (.inl rfl)
  · decide
  · decide

/-- 对该固定边界的每一份内部实现，两个指定动作都能补色。
    两次动作的起点与色名相同，实际分量则依内部状态而异。 -/
theorem same_two_for_all (h : Fiber c) :
    Proper (adjoin E rim) (insertColor (switchAt E (switchAt E c A C p) A D r) A) := by
  rcases (fixed_iff c).mp h with rfl | rfl
  · rw [step_px, step_ryx]
    exact Kempe.insert_iff.mpr ⟨proper_by_edges otherFinal (by decide),
      show ∀ i ∈ [p,q,r,s,t], otherFinal i ≠ A from by decide⟩
  · exact escape_two

/-! ## 保留所有阻挡路的存在性，仍会改变具体走法和两步干扰 -/

/-- 第一种实现中，x、y 两点就是两个旧分量之间的 C—D 干扰边。 -/
theorem clash_first : Kempe.Clash E first p r s t := by
  have pp : Link E first A C p p := .start (.inl rfl)
  have rr : Link E first A D r r := .start (.inl rfl)
  have px : Link E first A C p x := pp.step (.inl (by decide)) (.inr rfl)
  have ry : Link E first A D r y := rr.step (.inl (by decide)) (.inr rfl)
  exact ⟨x,y,px,rfl,ry,rfl,.inl (by decide)⟩

theorem stopped {P : V → Prop} {i j : V}
    (stop : ∀ k, E i k → ¬ P k) (path : Walk E P i j) : j = i := by
  induction path with
  | start => rfl
  | step _ e h ih =>
    rw [ih] at e
    exact (stop _ (e.elim id symm) h).elim

/-- 第二种实现中，p 的 AC 分量仅含 p，自然没有 C 点能够参与干扰。 -/
theorem no_clash_second : ¬ Kempe.Clash E second p r s t := by
  have check : ∀ k ∈ vertices, E p k → ¬ (second k = A ∨ second k = C) := by decide
  have iso : ∀ k, E p k → ¬ Two second A C k := fun k => check k (listed k)
  rintro ⟨i,_,path,ci,_⟩
  have eq : i = p := stopped iso path
  subst i
  exact (show A ≠ C by decide) ci

/-- 在两份着色中同时满足同一色对的点上行走。
    从 q 出发，p、r 都为 A，而 x、y 的 C、D 正好交换，故第一步就走不出。 -/
theorem no_shared_route {k : Color} (other : k = C ∨ k = D) {i : V} (away : i ≠ q) :
    ¬ Walk E (fun j => Two first B k j ∧ Two second B k j) q i := by
  have check : ∀ j ∈ vertices, E q j →
      ¬ ((first j = B ∨ first j = k) ∧ (second j = B ∨ second j = k)) := by
    rcases other with rfl | rfl <;> decide
  intro walk
  exact away (stopped (fun j => check j (listed j)) walk)

/-- 两对路在两份实现中分别存在。每一对都无法沿用原来的整条走法。 -/
theorem reroute_both :
    (Link E first B C q s ∧ Link E first B D q t) ∧
    (Link E second B C q s ∧ Link E second B D q t) ∧
    (¬ Walk E (fun i => Two first B C i ∧ Two second B C i) q s) ∧
    (¬ Walk E (fun i => Two first B D i ∧ Two second B D i) q t) :=
  ⟨two_routes first_ok.1 rfl first_ok.2.distinct,
    two_routes second_ok.1 rfl second_ok.2.distinct,
    no_shared_route (.inl rfl) (by decide), no_shared_route (.inr rfl) (by decide)⟩

/-! ## 加上中心后的九点两页书画法 -/

abbrev Node := Option V
abbrev Position := Fin 9
abbrev Arc := Position × Position

def order : List Node := [some p,some x,some q,some y,some r,some s,some z,some t,none]
def slot (i : Position) : Node := order.get i
def rank : Node → Position
  | some p => 0
  | some x => 1
  | some q => 2
  | some y => 3
  | some r => 4
  | some s => 5
  | some z => 6
  | some t => 7
  | none => 8

def upper : List Arc :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(0,8),
   (0,2),(2,4),(5,7),(2,8),(4,8),(5,8)]
def lower : List Arc := [(0,7),(1,3),(1,6),(3,6),(0,6),(4,6)]

def Listed (i j : Position) : Prop :=
  (i,j) ∈ upper ∨ (j,i) ∈ upper ∨ (i,j) ∈ lower ∨ (j,i) ∈ lower

def Noncrossing (page : List Arc) : Prop :=
  (∀ a ∈ page, a.1 < a.2) ∧
    ∀ a ∈ page, ∀ b ∈ page, ¬ (a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2)

local instance : DecidableRel (adjoin E rim) := by
  intro a b
  cases a <;> cases b <;> unfold adjoin <;> infer_instance

local instance : DecidableRel Listed := by
  intro i j
  unfold Listed
  infer_instance

theorem rank_slot : ∀ i, rank (slot i) = i := by decide

theorem slot_rank (u : Node) : slot (rank u) = u := by
  cases u with
  | none => rfl
  | some i => cases i <;> rfl

/-- 验证 21 条边全部被两页收录且同页弧无严格交替。
    未在此将这个组合画法转换为禁子式定义。 -/
theorem book_witness :
    Function.Injective slot ∧ (∀ u, ∃ i, slot i = u) ∧
    (∀ i : Position, adjoin E rim (slot i) (slot (i+1))) ∧
    (∀ i j : Position, adjoin E rim (slot i) (slot j) ↔ Listed i j) ∧
    (upper ++ lower).Nodup ∧ (upper ++ lower).length = 21 ∧
    Noncrossing upper ∧ Noncrossing lower := by
  refine ⟨fun {i j} h => (rank_slot i).symm.trans ((congrArg rank h).trans (rank_slot j)),
    fun u => ⟨_,slot_rank u⟩, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · decide
  · decide
  · decide
  · unfold Noncrossing; decide
  · unfold Noncrossing; decide

end Xinghan.LockedFiber
