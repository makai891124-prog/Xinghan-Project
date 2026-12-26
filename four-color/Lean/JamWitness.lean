import FiberSpectrum
import ThreeCount

/-!
# 两块等重时，固定边界的联合检验仍可能处处受阻

外圈 p q r s t 读 A B A C D，第一位按 BC 与 AD 分组。
逐个迫定 e、y、d、b，剩下 x 和 z 恰能互换。两个阻挡都必须改道，
但无论走哪条路，同一条真实边 y—d 总是干扰旧分量手术。
-/

namespace Xinghan.JamWitness

open Xinghan.Boundary (Color Proper)
open Xinghan.Kempe (Link Adj Walk Two)
open Xinghan.BitFiber (Same Jam)

inductive V where
  | p | q | r | s | t | b | x | e | y | z | d
  deriving DecidableEq

open V

def vertices : List V := [p,q,r,s,t,b,x,e,y,z,d]
def rim (u : V) : Prop := u ∈ [p,q,r,s,t]

def xseat : Shadow.Seat → V
  | .p => p
  | .q => q
  | .r => r
  | .s => s
  | .t => t

def ring : List (V × V) := [(p,q),(q,r),(r,s),(s,t),(t,p)]
def edges : List (V × V) := ring ++
  [(p,b),(p,y),(p,z),(q,x),(q,z),(r,b),(r,x),(r,d),(r,e),(s,e),(t,e),(t,y),
   (b,x),(b,y),(b,z),(b,d),(x,z),(e,y),(e,d),(y,d)]

def E (u v : V) : Prop := (u,v) ∈ edges ∨ (v,u) ∈ edges

instance : DecidablePred rim := fun _ => by unfold rim; infer_instance
instance : DecidableRel E := fun _ _ => by unfold E; infer_instance

theorem listed (i : V) : i ∈ vertices := by cases i <;> decide
theorem edge_table : BitFiber.EdgeTable E vertices :=
  fun i j _ => ⟨listed i,listed j⟩

def A : Color := (false,false)
def B : Color := (true,false)
def C : Color := (true,true)
def D : Color := (false,true)

def d₀ : V → Color
  | p | r => A
  | q | e | b => B
  | s | x | y => C
  | t | z | d => D

def d₁ : V → Color
  | p | r => A
  | q | e | b => B
  | s | z | y => C
  | t | x | d => D

def Fiber (c : V → Color) := Proper E c ∧ Same rim d₀ c

theorem proper_by_edges (c : V → Color) (check : ∀ h ∈ edges, c h.1 ≠ c h.2) :
    Proper E c := by
  rintro i j (ij|ji)
  · exact check (i,j) ij
  · exact Ne.symm (check (j,i) ji)

theorem ok₀ : Fiber d₀ := ⟨proper_by_edges _ (by decide),fun _ _ => rfl⟩

theorem ok₁ : Fiber d₁ :=
  ⟨proper_by_edges _ (by decide),show ∀ i ∈ [p,q,r,s,t], d₁ i = d₀ i from by decide⟩

theorem different : BitFiber.mask d₀ ≠ BitFiber.mask d₁ := by
  intro h
  exact Bool.noConfusion (congrFun h x)

theorem four (a : Color) : a = A ∨ a = B ∨ a = C ∨ a = D := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem fixed_iff (c : V → Color) : Fiber c ↔ c = d₀ ∨ c = d₁ := by
  constructor
  · rintro ⟨pr,bd⟩
    have hp : c p = A := bd p (by decide)
    have hq : c q = B := bd q (by decide)
    have hr : c r = A := bd r (by decide)
    have hs : c s = C := bd s (by decide)
    have ht : c t = D := bd t (by decide)
    have ne {i j : V} {a : Color} (h : c j = a) (edge : E i j) : c i ≠ a :=
      fun eq => pr i j edge (eq.trans h.symm)
    have he : c e = B := by
      rcases four (c e) with a|a|a|a
      · exact (ne hr (by decide) a).elim
      · exact a
      · exact (ne hs (by decide) a).elim
      · exact (ne ht (by decide) a).elim
    have hy : c y = C := by
      rcases four (c y) with a|a|a|a
      · exact (ne hp (by decide) a).elim
      · exact (ne he (by decide) a).elim
      · exact a
      · exact (ne ht (by decide) a).elim
    have hd : c d = D := by
      rcases four (c d) with a|a|a|a
      · exact (ne hr (by decide) a).elim
      · exact (ne he (by decide) a).elim
      · exact (ne hy (by decide) a).elim
      · exact a
    have hb : c b = B := by
      rcases four (c b) with a|a|a|a
      · exact (ne hr (by decide) a).elim
      · exact a
      · exact (ne hy (by decide) a).elim
      · exact (ne hd (by decide) a).elim
    have hx : c x = C ∨ c x = D :=
      ((four _).resolve_left (ne (i := x) hr (by decide))).resolve_left (ne hq (by decide))
    have hz : c z = C ∨ c z = D :=
      ((four _).resolve_left (ne (i := z) hp (by decide))).resolve_left (ne hq (by decide))
    rcases hx with hx|hx
    · have h := hz.resolve_left (ne hx (by decide))
      left
      funext u
      cases u <;> simp [d₀,hp,hq,hr,hs,ht,he,hy,hd,hb,hx,h]
    · have h := hz.resolve_right (ne hx (by decide))
      right
      funext u
      cases u <;> simp [d₁,hp,hq,hr,hs,ht,he,hy,hd,hb,hx,h]
  · rintro (rfl|rfl)
    · exact ok₀
    · exact ok₁

theorem jam {c : V → Color} (h : Fiber c) : Jam E xseat d₀ c := by
  have shape : ∃ i j, E q i ∧ E i b ∧ c i = C ∧ E q j ∧ E j b ∧ c j = D ∧
      c p = A ∧ c q = B ∧ c r = A ∧ c s = C ∧ c t = D ∧
      c b = B ∧ c e = B ∧ c y = C ∧ c d = D := by
    rcases (fixed_iff c).mp h with rfl|rfl
    · exact ⟨x,z,by decide⟩
    · exact ⟨z,x,by decide⟩
  obtain ⟨i,j,qi,ib,hi,qj,jb,hj,hp,hq,hr,hs,ht,hb,he,hy,hd⟩ := shape
  have route {k : Color} {u w a : V} (qu : E q u) (ub : E u b) (hu : c u = k)
      (bw : E b w) (we : E w e) (hw : c w = k) (ea : E e a) (ha : c a = k) :
      Link E c B k q a := by
    have start : Link E c B k q q := .start (.inl hq)
    have head := (start.step (.inl qu) (.inr hu)).step (.inl ub) (.inl hb)
    have mid := (head.step (.inl bw) (.inr hw)).step (.inl we) (.inl he)
    exact mid.step (.inl ea) (.inr ha)
  have pp : Link E c A C p p := .start (.inl hp)
  have rr : Link E c A D r r := .start (.inl hr)
  have py := pp.step (.inl (show E p y from by decide)) (.inr hy)
  have rd := rr.step (.inl (show E r d from by decide)) (.inr hd)
  exact ⟨route qi ib hi (by decide) (by decide) hy (by decide) hs,
    route qj jb hj (by decide) (by decide) hd (by decide) ht,
    y,d,py,hy,rd,hd,.inl (by decide)⟩

theorem symm {i j : V} (h : E i j) : E j i := Or.symm h

theorem chordless : ∀ i j, rim i → rim j →
    (E i j ↔ (i,j) ∈ ring ∨ (j,i) ∈ ring) := by
  have h : ∀ i ∈ [p,q,r,s,t], ∀ j ∈ [p,q,r,s,t],
      E i j ↔ (i,j) ∈ ring ∨ (j,i) ∈ ring := by decide
  exact fun i j a k => h i a j k

/-- 两份着色的共用双色区从 q 连第一步都无法走出。 -/
theorem no_shared_route {k : Color} (other : k = C ∨ k = D) {i : V} (away : i ≠ q) :
    ¬ Walk E (fun j => Two d₀ B k j ∧ Two d₁ B k j) q i := by
  have check : ∀ j ∈ vertices, E q j →
      ¬ ((d₀ j = B ∨ d₀ j = k) ∧ (d₁ j = B ∨ d₁ j = k)) := by
    rcases other with rfl|rfl <;> decide
  intro path
  apply away
  clear away
  induction path with
  | start => rfl
  | step _ edge c ih =>
    rw [ih] at edge
    exact (check _ (listed _) (edge.elim id symm) c).elim

theorem reroute :
    (¬ Walk E (fun j => Two d₀ B C j ∧ Two d₁ B C j) q s) ∧
    (¬ Walk E (fun j => Two d₀ B D j ∧ Two d₁ B D j) q t) :=
  ⟨no_shared_route (.inl rfl) (by decide),no_shared_route (.inr rfl) (by decide)⟩

/-! 十二点的两页嵌入证书，none 表示加回去的轮心。 -/
open Xinghan.Kempe (adjoin insertColor switchAt)
abbrev Node := Option V
abbrev Position := Fin 12
abbrev Arc := Position × Position

def order : List Node :=
  [none,some p,some q,some r,some x,some z,some b,some y,some d,some e,some s,some t]
def slot (i : Position) : Node := order.get i
def rank : Node → Position
  | none => 0
  | some p => 1
  | some q => 2
  | some r => 3
  | some x => 4
  | some z => 5
  | some b => 6
  | some y => 7
  | some d => 8
  | some e => 9
  | some s => 10
  | some t => 11

def upper : List Arc :=
  [(0,1),(0,2),(0,3),(0,10),(0,11),(1,2),(2,3),(3,4),(3,6),(3,8),(3,9),
    (3,10),(4,5),(4,6),(5,6),(6,7),(6,8),(7,8),(8,9),(9,10),(10,11)]
def lower : List Arc := [(1,5),(1,6),(1,7),(1,11),(2,4),(2,5),(7,9),(7,11),(9,11)]

def Listed (i j : Position) : Prop :=
  (i,j) ∈ upper ∨ (j,i) ∈ upper ∨ (i,j) ∈ lower ∨ (j,i) ∈ lower

def Noncrossing (page : List Arc) : Prop :=
  (∀ a ∈ page, a.1 < a.2) ∧
    ∀ a ∈ page, ∀ h ∈ page, ¬ (a.1 < h.1 ∧ h.1 < a.2 ∧ a.2 < h.2)

local instance : DecidableRel (adjoin E rim) := by
  intro i j
  cases i <;> cases j <;> unfold adjoin <;> infer_instance

local instance : DecidableRel Listed := by
  intro i j
  unfold Listed
  infer_instance

theorem rank_slot : ∀ i, rank (slot i) = i := by decide

theorem slot_rank (u : Node) : slot (rank u) = u := by
  cases u with
  | none => rfl
  | some i => cases i <;> rfl

/-- 三十条边逐条由两页覆盖，同一页上的端点不严格交替。
    此处未作两页画法与禁子式定义之间的转换。 -/
theorem book_witness :
    Function.Injective slot ∧ (∀ u, ∃ i, slot i = u) ∧
    (∀ i : Position, adjoin E rim (slot i) (slot (i+1))) ∧
    (∀ i j : Position, adjoin E rim (slot i) (slot j) ↔ Listed i j) ∧
    (upper ++ lower).Nodup ∧ (upper ++ lower).length = 30 ∧
    Noncrossing upper ∧ Noncrossing lower := by
  refine ⟨fun {i j} h => (rank_slot i).symm.trans ((congrArg rank h).trans (rank_slot j)),
    fun u => ⟨_,slot_rank u⟩, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · decide
  · decide
  · decide
  · unfold Noncrossing; decide
  · unfold Noncrossing; decide

/-! 即使指定联合检验的出口全部消失，换两条别的命令仍能补色。 -/

def repaint (c : V → Color) (a g : Color) (us : List V) (i : V) :=
  if i ∈ us then Kempe.flip a g (c i) else c i

theorem component {c : V → Color} {a g : Color} {i : V} (us : List V)
    (seed : i ∈ us)
    (reach : ∀ j ∈ us, Link E c a g i j)
    (closed : ∀ j ∈ us, ∀ k ∈ vertices, E j k → c k = a ∨ c k = g → k ∈ us) :
    switchAt E c a g i = repaint c a g us := by
  have full : Kempe.Closed E c a g (fun j => j ∈ us) :=
    ⟨fun {j} hj => (reach j hj).ends,
     fun {j k} hj edge hk => closed j hj k (listed k) (edge.elim id symm) hk⟩
  funext j
  unfold switchAt repaint
  split
  next h => exact Kempe.paint_in (reach j h)
  next h => exact Kempe.paint_out (fun path => h (full.follows seed path))

theorem internal : switchAt E d₀ C D x = d₁ := by
  have act : switchAt E d₀ C D x = repaint d₀ C D [x,z] := by
    apply component _ (by decide) _ (by decide)
    intro i hi
    have hx : Link E d₀ C D x x := .start (.inl rfl)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · exact hx
    · exact hx.step (.inl (by decide)) (.inr rfl)
  rw [act]
  funext i
  cases i <;> rfl

def mid₀ := repaint d₀ A D [p,t,z]
def mid₁ := repaint d₁ A D [p,t]
def end₀ := repaint mid₀ D C [p,y,d]
def end₁ := repaint mid₁ D C [p,y,d,z,x]

theorem start₀ : switchAt E d₀ A D p = mid₀ := by
  apply component _ (by decide) _ (by decide)
  intro i h
  have hp : Link E d₀ A D p p := .start (.inl rfl)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact hp
  · exact hp.step (.inl (by decide)) (.inr rfl)
  · exact hp.step (.inl (by decide)) (.inr rfl)

theorem start₁ : switchAt E d₁ A D p = mid₁ := by
  apply component _ (by decide) _ (by decide)
  intro i h
  have hp : Link E d₁ A D p p := .start (.inl rfl)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact hp
  · exact hp.step (.inl (by decide)) (.inr rfl)

theorem finish₀ : switchAt E mid₀ D C p = end₀ := by
  apply component _ (by decide) _ (by decide)
  intro i h
  have hp : Link E mid₀ D C p p := .start (.inl rfl)
  have hy : Link E mid₀ D C p y := hp.step (.inl (by decide)) (.inr rfl)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact hp
  · exact hy
  · exact hy.step (.inl (by decide)) (.inl rfl)

theorem finish₁ : switchAt E mid₁ D C p = end₁ := by
  apply component _ (by decide) _ (by decide)
  intro i h
  have hp : Link E mid₁ D C p p := .start (.inl rfl)
  have hy : Link E mid₁ D C p y := hp.step (.inl (by decide)) (.inr rfl)
  have hz : Link E mid₁ D C p z := hp.step (.inl (by decide)) (.inr rfl)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact hp
  · exact hy
  · exact hy.step (.inl (by decide)) (.inl rfl)
  · exact hz
  · exact hz.step (.inl (by decide)) (.inl rfl)

theorem same_two_for_all {c : V → Color} (h : Fiber c) :
    Kempe.Proper (adjoin E rim) (insertColor (switchAt E (switchAt E c A D p) D C p) D) := by
  refine Kempe.insert_iff.mpr ⟨Kempe.switchAt_proper
    (Kempe.switchAt_proper (fun {i j} edge => h.1 i j edge) _ _ _) _ _ _,?_⟩
  rcases (fixed_iff c).mp h with rfl|rfl
  · rw [start₀,finish₀]
    exact show ∀ i ∈ [p,q,r,s,t], end₀ i ≠ D from by decide
  · rw [start₁,finish₁]
    exact show ∀ i ∈ [p,q,r,s,t], end₁ i ≠ D from by decide

/-! ## 此图与五步动力学假设的分界

沿固定规则的前三步读出的重复色起点依次为 p、s、q。
第四步原本要从 t 换 DA，然而此时 t、r 已有 DA 路。
改由 s 换 BC 即可。下文逐次核验边界与当前分量。
-/

def lap₀a := repaint d₀ A C [p,y]
def lap₁a := repaint d₁ A C [p,y,z]
def lap₀b := repaint lap₀a C B [s,e]
def lap₁b := repaint lap₁a C B [s,e]
def lap₀c := repaint lap₀b B D [q,z,b,d]
def lap₁c := repaint lap₁b B D [q,x,b,d]

theorem first₀ : switchAt E d₀ A C p = lap₀a := by
  apply component _ (by decide) _ (by decide)
  intro i h
  have hp : Link E d₀ A C p p := .start (.inl rfl)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact hp
  · exact hp.step (.inl (by decide)) (.inr rfl)

theorem first₁ : switchAt E d₁ A C p = lap₁a := by
  apply component _ (by decide) _ (by decide)
  intro i h
  have hp : Link E d₁ A C p p := .start (.inl rfl)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact hp
  · exact hp.step (.inl (by decide)) (.inr rfl)
  · exact hp.step (.inl (by decide)) (.inr rfl)

theorem second_pair {c : V → Color} (h : c = lap₀a ∨ c = lap₁a) :
    switchAt E c C B s = repaint c C B [s,e] := by
  apply component _ (by decide)
  · intro i hi
    have hs : c s = C := by rcases h with rfl|rfl <;> rfl
    have he : c e = B := by rcases h with rfl|rfl <;> rfl
    have start : Link E c C B s s := .start (.inl hs)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · exact start
    · exact start.step (.inl (by decide)) (.inr he)
  · rcases h with rfl|rfl <;> decide

theorem third₀ : switchAt E lap₀b B D q = lap₀c := by
  apply component _ (by decide) _ (by decide)
  intro i hi
  have hq : Link E lap₀b B D q q := .start (.inl rfl)
  have hz : Link E lap₀b B D q z := hq.step (.inl (by decide)) (.inr rfl)
  have hb : Link E lap₀b B D q b := hz.step (.inl (by decide)) (.inl rfl)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact hq
  · exact hz
  · exact hb
  · exact hb.step (.inl (by decide)) (.inr rfl)

theorem third₁ : switchAt E lap₁b B D q = lap₁c := by
  apply component _ (by decide) _ (by decide)
  intro i hi
  have hq : Link E lap₁b B D q q := .start (.inl rfl)
  have hx : Link E lap₁b B D q x := hq.step (.inl (by decide)) (.inr rfl)
  have hb : Link E lap₁b B D q b := hx.step (.inl (by decide)) (.inl rfl)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact hq
  · exact hx
  · exact hb
  · exact hb.step (.inl (by decide)) (.inr rfl)

noncomputable def before_four (c : V → Color) :=
  switchAt E (switchAt E (switchAt E c A C p) C B s) B D q

def word (c : V → Color) := [c p,c q,c r,c s,c t]

theorem three_steps {c : V → Color} (h : Fiber c) :
    word (switchAt E c A C p) = [C,B,A,C,D] ∧
    word (switchAt E (switchAt E c A C p) C B s) = [C,B,A,B,D] ∧
    word (before_four c) = [C,D,A,B,D] ∧
    (before_four c = lap₀c ∨ before_four c = lap₁c) := by
  unfold before_four
  rcases (fixed_iff c).mp h with rfl|rfl
  · rw [first₀,second_pair (.inl rfl),show repaint lap₀a C B [s,e] = lap₀b from rfl,third₀]
    exact ⟨rfl,rfl,rfl,.inl rfl⟩
  · rw [first₁,second_pair (.inr rfl),show repaint lap₁a C B [s,e] = lap₁b from rfl,third₁]
    exact ⟨rfl,rfl,rfl,.inr rfl⟩

/-- 第四次的目标分量包含 r，行走为 t、y、b、r。 -/
theorem fourth_collision {c : V → Color} (h : Fiber c) :
    Link E (before_four c) D A t r := by
  have alt := (three_steps h).2.2.2
  have values : before_four c t = D ∧ before_four c y = A ∧
      before_four c b = D ∧ before_four c r = A := by
    rcases alt with h|h <;> rw [h] <;> exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨ht,hy,hb,hr⟩ := values
  have start : Link E (before_four c) D A t t := .start (.inl ht)
  have ty : Link E (before_four c) D A t y := start.step (.inl (by decide)) (.inr hy)
  have byb : Link E (before_four c) D A t b := ty.step (.inl (by decide)) (.inl hb)
  exact byb.step (.inl (by decide)) (.inr hr)

theorem fourth_exchange {c : V → Color} (h : Fiber c) :
    switchAt E (before_four c) B C s = repaint (before_four c) B C [s,e,d] := by
  have alt := (three_steps h).2.2.2
  apply component _ (by decide)
  · intro i hi
    have values : before_four c s = B ∧ before_four c e = C ∧ before_four c d = B := by
      rcases alt with h|h <;> rw [h] <;> exact ⟨rfl,rfl,rfl⟩
    obtain ⟨hs,he,hd⟩ := values
    have start : Link E (before_four c) B C s s := .start (.inl hs)
    have se : Link E (before_four c) B C s e := start.step (.inl (by decide)) (.inr he)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact start
    · exact se
    · exact se.step (.inl (by decide)) (.inl hd)
  · rcases alt with h|h <;> rw [h] <;> decide

theorem fourth_exit {c : V → Color} (h : Fiber c) :
    word (switchAt E (before_four c) B C s) = [C,D,A,C,D] ∧
    Kempe.Proper (adjoin E rim) (insertColor (switchAt E (before_four c) B C s) B) := by
  have alt := (three_steps h).2.2.2
  constructor
  · rw [fourth_exchange h]
    rcases alt with h|h <;> rw [h] <;> rfl
  · refine Kempe.insert_iff.mpr ⟨?_,?_⟩
    · unfold before_four
      repeat' apply Kempe.switchAt_proper
      exact fun {i j} edge => h.1 i j edge
    · rw [fourth_exchange h]
      rcases alt with h|h <;> rw [h] <;>
        exact show ∀ i ∈ [p,q,r,s,t], _ ≠ B from by decide

end Xinghan.JamWitness
