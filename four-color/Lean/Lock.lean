import Kempe

/-!
单步换色的极限。先证明一个与图大小、平面性无关的命题，再给出一个
五边形反例。旧图中的中心只是占位符，换色约束不作用于它。
-/
namespace Xinghan.Lock

abbrev Color := Bool × Bool

variable {V : Type}

def Proper (E : V → V → Prop) (f : V → Color) : Prop :=
  ∀ ⦃u v⦄, E u v → f u ≠ f v

/-- 允许任意点逐点决定是否交换 x 和 y。比只交换一个双色分量更宽。 -/
def MoveOn (P : V → Prop) (x y : Color) (f g : V → Color) : Prop :=
  ∀ v, P v → g v = f v ∨ (f v = x ∧ g v = y) ∨ (f v = y ∧ g v = x)

def UsesAll (P : V → Prop) (f : V → Color) : Prop :=
  ∀ z, ∃ v, P v ∧ f v = z

/-- 两个不同色类之间至少有一条边，两端都属于被观察的集合 P。 -/
def Touch (E : V → V → Prop) (P : V → Prop) (f : V → Color) : Prop :=
  ∀ x y : Color, x ≠ y → ∃ u v, P u ∧ P v ∧ E u v ∧ f u = x ∧ f v = y

theorem pair_survives {E : V → V → Prop} {P : V → Prop} {f g : V → Color}
    {x y : Color} (hp : Proper E g) (hm : MoveOn P x y f g)
    {u v : V} (hu : P u) (hv : P v) (e : E u v) (fx : f u = x) (fy : f v = y) :
    (g u = x ∧ g v = y) ∨ (g u = y ∧ g v = x) := by
  have gu : g u = x ∨ g u = y := by
    rcases hm u hu with h | h | h
    · exact .inl (h.trans fx)
    · exact .inr h.2
    · exact .inl h.2
  have gv : g v = x ∨ g v = y := by
    rcases hm v hv with h | h | h
    · exact .inr (h.trans fy)
    · exact .inr h.2
    · exact .inl h.2
  rcases gu with a | a <;> rcases gv with b | b
  · exact False.elim (hp e (a.trans b.symm))
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨a,b⟩
  · exact False.elim (hp e (a.trans b.symm))

/-- 只要旧色类两两相接，合法的单次双色动作就不能腾出任何一种颜色。 -/
theorem all_survive {E : V → V → Prop} {P : V → Prop} {f g : V → Color}
    {x y : Color} (used : UsesAll P f) (touch : Touch E P f)
    (hp : Proper E g) (hm : MoveOn P x y f g) : UsesAll P g := by
  intro z
  obtain ⟨w, hw, fw⟩ := used z
  by_cases hxy : x = y
  · subst y
    refine ⟨w, hw, ?_⟩
    rcases hm w hw with h | h | h
    · exact h.trans fw
    · exact h.2.trans (h.1.symm.trans fw)
    · exact h.2.trans (h.1.symm.trans fw)
  obtain ⟨u,v,hu,hv,e,fx,fy⟩ := touch x y hxy
  have keep := pair_survives hp hm hu hv e fx fy
  by_cases hzx : z = x
  · rcases keep with h | h
    · exact ⟨u,hu,h.1.trans hzx.symm⟩
    · exact ⟨v,hv,h.2.trans hzx.symm⟩
  by_cases hzy : z = y
  · rcases keep with h | h
    · exact ⟨v,hv,h.2.trans hzy.symm⟩
    · exact ⟨u,hu,h.1.trans hzy.symm⟩
  refine ⟨w,hw,?_⟩
  rcases hm w hw with h | h | h
  · exact h.trans fw
  · exact False.elim (hzx (fw.symm.trans h.1))
  · exact False.elim (hzy (fw.symm.trans h.1))

inductive Vertex where
  | a | b | c | d | e | hub
  deriving DecidableEq, Repr

open Vertex

def vertices : List Vertex := [a,b,c,d,e,hub]

theorem mem_vertices (v : Vertex) : v ∈ vertices := by
  cases v <;> simp [vertices]

def Rim (v : Vertex) : Prop := v ≠ hub

def Core (u : Vertex) : Prop := u = a ∨ u = c ∨ u = d

def Tip (u v : Vertex) : Prop :=
  (u = b ∧ (v = a ∨ v = c)) ∨ (u = e ∧ (v = a ∨ v = d))

/-- 五边形 abcde 及两条弦 ac、ad。 -/
def RimEdge (u v : Vertex) : Prop :=
  (Core u ∧ Core v ∧ u ≠ v) ∨ Tip u v ∨ Tip v u

def Edge (u v : Vertex) : Prop :=
  RimEdge u v ∨ (u = hub ∧ Rim v) ∨ (Rim u ∧ v = hub)

theorem rim_symmetric {u v : Vertex} (h : RimEdge u v) : RimEdge v u := by
  rcases h with h | h | h
  · exact .inl ⟨h.2.1,h.1,Ne.symm h.2.2⟩
  · exact .inr (.inr h)
  · exact .inr (.inl h)

def red : Color := (false,false)
def blue : Color := (false,true)
def green : Color := (true,false)
def gold : Color := (true,true)

def old : Vertex → Color
  | a => red
  | b | e => blue
  | c => green
  | d | hub => gold

def mid : Vertex → Color
  | a => red
  | b => blue
  | c | e => green
  | d | hub => gold

def fresh : Vertex → Color
  | a => red
  | b | d => blue
  | c | e => green
  | hub => gold

theorem four_names (z : Color) : z = red ∨ z = blue ∨ z = green ∨ z = gold := by
  obtain ⟨p,q⟩ := z
  cases p
  · cases q
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · cases q
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))

theorem core_rim {u : Vertex} (h : Core u) : Rim u := by
  rcases h with rfl | rfl | rfl <;> intro h <;> cases h

theorem cover (z : Color) : z = blue ∨ ∃ u, Core u ∧ old u = z := by
  rcases four_names z with rfl | rfl | rfl | rfl
  · exact .inr ⟨a,.inl rfl,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨c,.inr (.inl rfl),rfl⟩
  · exact .inr ⟨d,.inr (.inr rfl),rfl⟩

theorem old_all : UsesAll Rim old := by
  intro z
  rcases cover z with rfl | ⟨u,h,eq⟩
  · exact ⟨b, (fun h => nomatch h), rfl⟩
  · exact ⟨u,core_rim h,eq⟩

theorem blue_touches_core {u : Vertex} (h : Core u) :
    ∃ v, Rim v ∧ old v = blue ∧ RimEdge v u := by
  rcases h with rfl | rfl | rfl
  · exact ⟨b, (fun h => nomatch h), rfl, .inr (.inl (.inl ⟨rfl,.inl rfl⟩))⟩
  · exact ⟨b, (fun h => nomatch h), rfl, .inr (.inl (.inl ⟨rfl,.inr rfl⟩))⟩
  · exact ⟨e, (fun h => nomatch h), rfl, .inr (.inl (.inr ⟨rfl,.inr rfl⟩))⟩

theorem old_touch : Touch RimEdge Rim old := by
  intro x y hxy
  rcases cover x with rfl | ⟨u,hu,fu⟩ <;> rcases cover y with rfl | ⟨v,hv,fv⟩
  · exact False.elim (hxy rfl)
  · obtain ⟨w,hw,fw,hwv⟩ := blue_touches_core hv
    exact ⟨w,v,hw,core_rim hv,hwv,fw,fv⟩
  · obtain ⟨w,hw,fw,hwu⟩ := blue_touches_core hu
    exact ⟨u,w,core_rim hu,hw,rim_symmetric hwu,fu,fw⟩
  · have ne : u ≠ v := fun h => hxy (fu.symm.trans ((congrArg old h).trans fv))
    exact ⟨u,v,core_rim hu,core_rim hv,.inl ⟨hu,hv,ne⟩,fu,fv⟩

theorem no_one_move (g : Vertex → Color) (x y : Color)
    (h : MoveOn Rim x y old g) : ¬ Proper Edge g := by
  intro hg
  have hp : Proper RimEdge g := fun _ _ huv => hg (.inl huv)
  obtain ⟨v,hv,eq⟩ := all_survive old_all old_touch hp h (g hub)
  exact hg (.inr (.inr ⟨hv,rfl⟩)) eq

theorem no_zero_move (g : Vertex → Color) (h : ∀ v, Rim v → g v = old v) :
    ¬ Proper Edge g :=
  no_one_move g red blue (fun v hv => .inl (h v hv))

/-- 单点分量。有向关系也允许，故须检查两个方向的邻居。 -/
structure IsolatedSwap (E : V → V → Prop) (u : V) (f g : V → Color) : Prop where
  changes : f u ≠ g u
  elsewhere : ∀ v, v ≠ u → g v = f v
  isolated : ∀ v, E u v ∨ E v u → f v ≠ f u ∧ f v ≠ g u

theorem IsolatedSwap.legal {E : V → V → Prop} {u : V} {f g : V → Color}
    (s : IsolatedSwap E u f g) (hf : Proper E f) : Proper E g := by
  intro v w e
  by_cases hv : v = u
  · subst v
    have hw : w ≠ u := by intro h; subst w; exact hf e rfl
    rw [s.elsewhere w hw]
    exact Ne.symm (s.isolated w (.inl e)).2
  by_cases hw : w = u
  · subst w
    rw [s.elsewhere v hv]
    exact (s.isolated v (.inr e)).2
  rw [s.elsewhere v hv,s.elsewhere w hw]
  exact hf e

theorem IsolatedSwap.move {E : V → V → Prop} {u : V} {f g : V → Color}
    (s : IsolatedSwap E u f g) (P : V → Prop) : MoveOn P (f u) (g u) f g := by
  intro v _
  by_cases h : v = u
  · subst v; exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inl (s.elsewhere _ h)

def decode : Color → Vertex
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => d

theorem decode_core {v : Vertex} (h : Core v) : decode (old v) = v := by
  rcases h with rfl | rfl | rfl <;> rfl

theorem old_tip {u v : Vertex} (h : Tip u v) : old u ≠ old v := by
  rcases h with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩ <;> intro eq <;> cases eq

theorem old_proper : Proper RimEdge old := by
  intro u v h
  rcases h with ⟨hu,hv,ne⟩ | h | h
  · intro eq
    exact ne ((decode_core hu).symm.trans ((congrArg decode eq).trans (decode_core hv)))
  · exact old_tip h
  · exact Ne.symm (old_tip h)

theorem next_e {v : Vertex} (h : RimEdge e v) : v = a ∨ v = d := by
  rcases h with ⟨h | h | h,_⟩ | (⟨h,_⟩ | ⟨_,q⟩) |
    (⟨_,h | h⟩ | ⟨_,h | h⟩)
  all_goals first | exact q | cases h

theorem next_d {v : Vertex} (h : RimEdge d v) : v = a ∨ v = c ∨ v = e := by
  rcases h with ⟨_,hv,ne⟩ | (⟨h,_⟩ | ⟨h,_⟩) | (⟨_,h | h⟩ | ⟨he,_⟩)
  · rcases hv with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact False.elim (ne rfl)
  all_goals first | exact Or.inr (.inr he) | cases h

/-- 第一次只动 e，蓝变绿。e 的邻居只有 a 和 d。 -/
theorem first_swap : IsolatedSwap RimEdge e old mid where
  changes := by intro h; cases h
  elsewhere v h := by cases v <;> first | rfl | exact False.elim (h rfl)
  isolated v hv := by
    have he := next_e (hv.elim id rim_symmetric)
    rcases he with rfl | rfl <;> constructor <;> intro eq <;> cases eq

theorem mid_proper : Proper RimEdge mid := first_swap.legal old_proper

/-- 第二次只动 d，金变蓝。d 的三个邻居 a、c、e 此时都不再用蓝色。 -/
theorem second_swap : IsolatedSwap RimEdge d mid fresh where
  changes := by intro h; cases h
  elsewhere v h := by cases v <;> first | rfl | exact False.elim (h rfl)
  isolated v hv := by
    have hd := next_d (hv.elim id rim_symmetric)
    rcases hd with rfl | rfl | rfl <;> constructor <;> intro eq <;> cases eq

theorem fresh_free (v : Vertex) (hv : Rim v) : fresh v ≠ fresh hub := by
  cases v <;> first | exact False.elim (hv rfl) | intro eq; cases eq

theorem fresh_proper : Proper Edge fresh := by
  intro u v h
  rcases h with h | ⟨rfl,hv⟩ | ⟨hu,rfl⟩
  · exact second_swap.legal mid_proper h
  · exact Ne.symm (fresh_free v hv)
  · exact fresh_free u hu

/-- 这个给定着色恰好需要两次单分量交换。即使放宽一次操作使其可同时交换
任意多个同色对的分量，也不能缩到一步。 -/
theorem exactly_two :
    Proper RimEdge old ∧
    (∀ g x y, MoveOn Rim x y old g → ¬ Proper Edge g) ∧
    IsolatedSwap RimEdge e old mid ∧ Proper RimEdge mid ∧
    IsolatedSwap RimEdge d mid fresh ∧ Proper Edge fresh :=
  ⟨old_proper,no_one_move,first_swap,mid_proper,second_swap,fresh_proper⟩

/-- 任意区域的 Kempe.paint 都服从上面的逐点变化限制。 -/
theorem paint_move {V : Type} (P : V → Prop) (c : V → Color) (x y : Color)
    (U : V → Prop) : MoveOn P x y c (Kempe.paint c x y U) := by
  intro v _
  by_cases hu : U v
  · rw [Kempe.paint_in hu]
    by_cases hx : c v = x
    · exact .inr (.inl ⟨hx, by simp [Kempe.flip, hx]⟩)
    by_cases hy : c v = y
    · exact .inr (.inr ⟨hy, by simp only [Kempe.flip, ite_eq_right hx, ite_eq_left hy]⟩)
    exact .inl (by simp [Kempe.flip, hx, hy])
  · exact .inl (Kempe.paint_out hu)

/-- 同一对颜色的任意多个分量一起交换，边界仍用满四色。 -/
theorem still_all (x y : Color) (U : Vertex → Prop)
    (h : Kempe.Closed RimEdge old x y U) :
    UsesAll Rim (Kempe.paint old x y U) :=
  all_survive old_all old_touch (Kempe.swap_proper old_proper h)
    (paint_move Rim old x y U)

/-- 特别地，以任意顶点为起点的一次双色分量交换都不能腾色。 -/
theorem single_no_hole (x y : Color) (v : Vertex) :
    UsesAll Rim (Kempe.paint old x y (Kempe.Link RimEdge old x y v)) :=
  still_all x y _ (Kempe.component_closed RimEdge old x y v)

/-- 单点分量确实是以 u 为起点的整个双色连通分量。 -/
theorem IsolatedSwap.realize {V : Type} {E : V → V → Prop} {u : V} {f g : V → Color}
    (s : IsolatedSwap E u f g) :
    g = Kempe.paint f (f u) (g u) (Kempe.Link E f (f u) (g u) u) := by
  funext v
  by_cases h : v = u
  · subst v
    have start : Kempe.Link E f (f u) (g u) u u := .start (.inl rfl)
    rw [Kempe.paint_in start]
    simp [Kempe.flip]
  have only : ∀ w, Kempe.Link E f (f u) (g u) u w → w = u := by
    intro w link
    induction link with
    | start => rfl
    | step _ adj two ih =>
      rw [ih] at adj
      have ex := s.isolated _ adj
      exact False.elim (two.elim ex.1 ex.2)
  have outside : ¬ Kempe.Link E f (f u) (g u) u v := fun link => h (only v link)
  rw [Kempe.paint_out outside, s.elsewhere v h]

/-- 以下两次是严格按 Kempe.Link 定义的单分量交换。 -/
theorem two_realized :
    mid = Kempe.paint old blue green (Kempe.Link RimEdge old blue green Vertex.e) ∧
    fresh = Kempe.paint mid gold blue (Kempe.Link RimEdge mid gold blue Vertex.d) ∧
    Proper Edge fresh :=
  ⟨first_swap.realize,second_swap.realize,fresh_proper⟩
end Xinghan.Lock
