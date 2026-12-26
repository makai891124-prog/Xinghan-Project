import Std

/-!
# 边界上的两色换位

图可以无限。只使用二色路径与换位，没有平面性公理。
所有“能否换出一个空色”的等价都相对于已给的着色。
-/

namespace Xinghan.Kempe

universe u
variable {V : Type u}

abbrev Color := Bool × Bool

def Proper (E : V → V → Prop) (c : V → Color) : Prop :=
  ∀ ⦃x y⦄, E x y → c x ≠ c y

def Adj (E : V → V → Prop) (x y : V) : Prop := E x y ∨ E y x

theorem Adj.symm {E : V → V → Prop} {x y : V} (h : Adj E x y) : Adj E y x :=
  Or.symm h

/-- 只在 ok 内行走，起点和终点也须在内。 -/
inductive Walk (E : V → V → Prop) (ok : V → Prop) : V → V → Prop
  | start {x} (hx : ok x) : Walk E ok x x
  | step {x y z} (prev : Walk E ok x y) (edge : Adj E y z) (hz : ok z) :
      Walk E ok x z

def Two (c : V → Color) (a b : Color) (x : V) : Prop := c x = a ∨ c x = b

abbrev Link (E : V → V → Prop) (c : V → Color) (a b : Color) : V → V → Prop :=
  Walk E (Two c a b)

/-- 在两个颜色之间换位，其余颜色不变。 -/
def flip (a b t : Color) : Color := if t = a then b else if t = b then a else t

theorem flip_flip (a b t : Color) : flip a b (flip a b t) = t := by
  by_cases h : t = a
  · subst t
    by_cases e : b = a <;> simp [flip, e]
  by_cases k : t = b
  · subst t
    simp [flip, h]
  simp [flip, h, k]

/-- U 是若干个完整二色连通分量的并。 -/
structure Closed (E : V → V → Prop) (c : V → Color) (a b : Color)
    (U : V → Prop) : Prop where
  inside : ∀ {x}, U x → Two c a b x
  next : ∀ {x y}, U x → Adj E x y → Two c a b y → U y

noncomputable def paint (c : V → Color) (a b : Color) (U : V → Prop) (x : V) : Color := by
  classical
  exact if U x then flip a b (c x) else c x

variable {E : V → V → Prop} {c : V → Color} {a b : Color}
  {U N : V → Prop} {x y : V}

theorem Walk.ends {ok : V → Prop} (w : Walk E ok x y) : ok y := by
  cases w with
  | start h => exact h
  | step _ _ h => exact h

theorem Closed.follows (h : Closed E c a b U) (hx : U x) (w : Link E c a b x y) :
    U y := by
  induction w with
  | start => exact hx
  | step _ edge hz ih => exact h.next ih edge hz

theorem component_closed (E : V → V → Prop) (c : V → Color) (a b : Color) (x : V) :
    Closed E c a b (Link E c a b x) where
  inside w := w.ends
  next w e h := w.step e h

theorem paint_in (h : U x) : paint c a b U x = flip a b (c x) := by
  simp [paint, h]

theorem paint_out (h : ¬ U x) : paint c a b U x = c x := by
  simp [paint, h]

/-- 跨出 U 的边的另一端不含这两个颜色，故换位后不会撞色。 -/
theorem across (h : Closed E c a b U) (e : Adj E x y) (hx : U x) (hy : ¬ U y) :
    paint c a b U x ≠ paint c a b U y := by
  rw [paint_in hx, paint_out hy]
  have outsider : ¬ Two c a b y := fun ht => hy (h.next hx e ht)
  intro eq
  apply outsider
  unfold Two
  rw [← eq]
  rcases h.inside hx with hp | hp
  · exact Or.inr (by simp [flip, hp])
  · exact Or.inl (by by_cases e : b = a <;> simp [flip, hp, e])

/-- 任意个完整分量的同时交换保持合法着色。 -/
theorem swap_proper (hc : Proper E c) (h : Closed E c a b U) :
    Proper E (paint c a b U) := by
  intro x y e
  have edge : Adj E x y := Or.inl e
  by_cases hx : U x
  · by_cases hy : U y
    · rw [paint_in hx, paint_in hy]
      intro he
      exact hc e (by simpa only [flip_flip] using congrArg (flip a b) he)
    · exact across h edge hx hy
  · by_cases hy : U y
    · exact (across h edge.symm hy hx).symm
    · rw [paint_out hx, paint_out hy]
      exact hc e

def Missing (N : V → Prop) (d : V → Color) (a : Color) : Prop :=
  ∀ x, N x → d x ≠ a

/-- 对任何指定分量集的精确判据。 -/
theorem paint_free_iff (hab : a ≠ b) :
    Missing N (paint c a b U) a ↔
      (∀ x, N x → c x = a → U x) ∧ (∀ y, N y → c y = b → ¬ U y) := by
  constructor
  · intro hm
    constructor
    · intro x nx ax
      by_cases hx : U x
      · exact hx
      · exact (hm x nx ((paint_out hx).trans ax)).elim
    · intro y ny by' hy
      apply hm y ny
      rw [paint_in hy, by']
      simp [flip, Ne.symm hab]
  · rintro ⟨takeA, skipB⟩ x nx
    by_cases hx : U x
    · rw [paint_in hx]
      have nb : c x ≠ b := fun h => skipB x nx h hx
      by_cases ha : c x = a
      · simp [flip, ha, Ne.symm hab]
      · simp [flip, ha, nb]
    · rw [paint_out hx]
      exact fun h => hx (takeA x nx h)

/-- 单个分量必须收进所有边界 a 点且避开全部边界 b 点。 -/
theorem single_free_iff (hab : a ≠ b) :
    Missing N (paint c a b (Link E c a b x)) a ↔
    (∀ u, N u → c u = a → Link E c a b x u) ∧
    (∀ v, N v → c v = b → ¬ Link E c a b x v) :=
  paint_free_iff hab

def Free (E : V → V → Prop) (c : V → Color) (N : V → Prop) (a b : Color) : Prop :=
  ∃ U, Closed E c a b U ∧ Missing N (paint c a b U) a

/-- 放宽到任意个完整分量，唯一障碍恰是一条连接两色边界的二色路。 -/
theorem free_iff_no_link (hab : a ≠ b) :
    Free E c N a b ↔
    ∀ x y, N x → N y → c x = a → c y = b → ¬ Link E c a b x y := by
  constructor
  · rintro ⟨U, hu, hm⟩ x y nx ny ax by' w
    obtain ⟨takeA, skipB⟩ := (paint_free_iff hab).mp hm
    exact skipB y ny by' (hu.follows (takeA x nx ax) w)
  · intro h
    let S := fun y => ∃ x, N x ∧ c x = a ∧ Link E c a b x y
    refine ⟨S, ?_, (paint_free_iff hab).mpr ⟨?_, ?_⟩⟩
    · constructor
      · rintro y ⟨_, _, _, w⟩
        exact w.ends
      · rintro y z ⟨x, nx, ax, w⟩ e hz
        exact ⟨x, nx, ax, w.step e hz⟩
    · exact fun x nx ax => ⟨x, nx, ax, Walk.start (Or.inl ax)⟩
    · rintro y ny by' ⟨x, nx, ax, w⟩
      exact h x y nx ny ax by' w

def adjoin (E : V → V → Prop) (N : V → Prop) : Option V → Option V → Prop
  | some x, some y => E x y
  | some x, none => N x
  | none, some y => N y
  | none, none => False

def insertColor (d : V → Color) (a : Color) : Option V → Color
  | some x => d x
  | none => a

def Fillable (E : V → V → Prop) (N : V → Prop) : Prop :=
  ∃ d, Proper (adjoin E N) d

theorem insert_iff : Proper (adjoin E N) (insertColor c a) ↔ Proper E c ∧ Missing N c a := by
  constructor
  · exact fun h => ⟨fun {x y} e => h (x := some x) (y := some y) e,
      fun x hx => h (x := some x) (y := none) hx⟩
  · rintro ⟨hc, hm⟩ (_|x) (_|y) e
    · exact False.elim e
    · exact (hm y e).symm
    · exact hm x e
    · exact hc (x := x) (y := y) e

theorem Free.fill (h : Free E c N a b) (hc : Proper E c) : Fillable E N := by
  obtain ⟨_, hu, hm⟩ := h
  exact ⟨_, insert_iff.mpr ⟨swap_proper hc hu, hm⟩⟩

/-- 仅改动第一个边界点所在的二色分量。如果该颜色只出现一次，
    并且没有另一颜色的边界点可达，便可以补上中心。 -/
theorem unique_fill (hc : Proper E c) (hab : a ≠ b)
    (one : ∀ u, N u → c u = a → u = x)
    (stop : ∀ v, N v → c v = b → ¬ Link E c a b x v) :
    Fillable E N := by
  have hfree : Free E c N a b := by
    refine ⟨_, component_closed E c a b x, (single_free_iff hab).mpr ⟨?_, stop⟩⟩
    intro u nu au
    rw [one u nu au] at *
    exact Walk.start (Or.inl au)
  exact hfree.fill hc

/-- 一旦 x、y 的颜色分别仅出现在该点，断路就足够。 -/
theorem break_fill (hc : Proper E c) (hab : c x ≠ c y)
    (one : ∀ u, N u → c u = c x → u = x)
    (two : ∀ v, N v → c v = c y → v = y)
    (stop : ¬ Link E c (c x) (c y) x y) :
    Fillable E N := by
  apply unique_fill hc hab one
  intro v nv ev
  rw [two v nv ev]
  exact stop

def FourN (p q r s : V) (x : V) : Prop := x = p ∨ x = q ∨ x = r ∨ x = s

/-- 缺口周围沿给定顺序的四个互异色。 -/
structure Distinct (c : V → Color) (p q r s : V) : Prop where
  pq : c p ≠ c q
  pr : c p ≠ c r
  ps : c p ≠ c s
  qr : c q ≠ c r
  qs : c q ≠ c s
  rs : c r ≠ c s

variable {p q r s t : V}

theorem Distinct.injective (h : Distinct c p q r s) :
    ∀ u v, FourN p q r s u → FourN p q r s v → c u = c v → u = v := by
  obtain ⟨pq, pr, ps, qr, qs, rs⟩ := h
  rintro u v (rfl|rfl|rfl|rfl) (rfl|rfl|rfl|rfl)
  all_goals exact fun e => by first | rfl | contradiction | symm at e; contradiction

/-- 两组对角二色路互不相交。这里给出互斥的两个支撑集，比简单路更易复用。 -/
def DisjointWalks (E : V → V → Prop) (p q r s : V) : Prop :=
  ∃ A B, Walk E A p r ∧ Walk E B q s ∧ ∀ x, A x → B x → False

/-- p,r 和 q,s 在同一面交替出现时所需的不交叉条件。
    它是独立的图性质，不引用颜色或任何可着色性假设。 -/
def Noncrossing (E : V → V → Prop) (p q r s : V) : Prop :=
  ¬ DisjointWalks E p q r s

theorem opposed_links_disjoint (hd : Distinct c p q r s)
    (left : Link E c (c p) (c r) p r)
    (right : Link E c (c q) (c s) q s) :
    DisjointWalks E p q r s := by
  refine ⟨_, _, left, right, ?_⟩
  rintro x (hp|hr) (hq|hs)
  · exact hd.pq (hp.symm.trans hq)
  · exact hd.ps (hp.symm.trans hs)
  · exact hd.qr (hq.symm.trans hr)
  · exact hd.rs (hr.symm.trans hs)

/-- 四邻点四个颜色。两个对角方向至少有一个断开时，直接补中心。 -/
theorem four_of_break (hc : Proper E c) (hd : Distinct c p q r s)
    (stop : (¬ Link E c (c p) (c r) p r) ∨ (¬ Link E c (c q) (c s) q s)) :
    Fillable E (FourN p q r s) := by
  rcases stop with left | right
  · exact break_fill hc hd.pr
      (fun u nu => hd.injective u p nu (.inl rfl))
      (fun v nv => hd.injective v r nv (.inr (.inr (.inl rfl)))) left
  · exact break_fill hc hd.qs
      (fun u nu => hd.injective u q nu (.inr (.inl rfl)))
      (fun v nv => hd.injective v s nv (.inr (.inr (.inr rfl)))) right

theorem four_or_disjoint (hc : Proper E c) (hd : Distinct c p q r s) :
    Fillable E (FourN p q r s) ∨ DisjointWalks E p q r s := by
  by_cases left : Link E c (c p) (c r) p r
  · by_cases right : Link E c (c q) (c s) q s
    · exact .inr (opposed_links_disjoint hd left right)
    · exact .inl (four_of_break hc hd (.inr right))
  · exact .inl (four_of_break hc hd (.inl left))

theorem four_of_noncrossing (hc : Proper E c) (hd : Distinct c p q r s)
    (hn : Noncrossing E p q r s) : Fillable E (FourN p q r s) :=
  (four_or_disjoint hc hd).resolve_right hn

/-- 只用色表有四项这一事实，从未枚举图、路径或边界着色。 -/
def palette : List Color := [(false,false), (false,true), (true,false), (true,true)]

theorem palette_all (a : Color) : a ∈ palette := by
  rcases a with ⟨_ | _, _ | _⟩ <;> simp [palette]

theorem palette_nodup : palette.Nodup := by
  simp [palette]

theorem three_miss (a b d : Color) : ∃ t : Color, t ≠ a ∧ t ≠ b ∧ t ≠ d := by
  apply Classical.byContradiction
  intro h
  have sub : palette ⊆ [a,b,d] := by
    intro t _
    by_cases ha : t = a
    · simp [ha]
    by_cases hb : t = b
    · simp [hb]
    by_cases hd : t = d
    · simp [hd]
    exact (h ⟨t, ha, hb, hd⟩).elim
  have small : 4 ≤ 3 := palette_nodup.length_le_of_subset sub
  exact False.elim (Nat.not_succ_le_self 3 small)

theorem three_fill {d : Color} (hc : Proper E c)
    (cover : ∀ u, N u → c u = a ∨ c u = b ∨ c u = d) : Fillable E N := by
  obtain ⟨t, na, nb, nd⟩ := three_miss a b d
  refine ⟨insertColor c t, insert_iff.mpr ⟨hc, ?_⟩⟩
  intro u nu ht
  rcases cover u nu with ha | hb | hd
  · exact na (ht.symm.trans ha)
  · exact nb (ht.symm.trans hb)
  · exact nd (ht.symm.trans hd)

/-- 不需要预设四邻点已有四个颜色。 -/
theorem four_fill (hc : Proper E c) (hn : Noncrossing E p q r s) :
    Fillable E (FourN p q r s) := by
  by_cases pq : c p = c q
  · apply three_fill (a := c q) (b := c r) (d := c s) hc
    rintro u (rfl|rfl|rfl|rfl) <;> simp_all only [or_true, true_or, eq_self]
  by_cases pr : c p = c r
  · apply three_fill (a := c q) (b := c r) (d := c s) hc
    rintro u (rfl|rfl|rfl|rfl) <;> simp_all only [or_true, true_or, eq_self]
  by_cases ps : c p = c s
  · apply three_fill (a := c q) (b := c r) (d := c s) hc
    rintro u (rfl|rfl|rfl|rfl) <;> simp_all only [or_true, true_or, eq_self]
  by_cases qr : c q = c r
  · apply three_fill (a := c p) (b := c r) (d := c s) hc
    rintro u (rfl|rfl|rfl|rfl) <;> simp_all only [or_true, true_or, eq_self]
  by_cases qs : c q = c s
  · apply three_fill (a := c p) (b := c r) (d := c s) hc
    rintro u (rfl|rfl|rfl|rfl) <;> simp_all only [or_true, true_or, eq_self]
  by_cases rs : c r = c s
  · apply three_fill (a := c p) (b := c q) (d := c s) hc
    rintro u (rfl|rfl|rfl|rfl) <;> simp_all only [or_true, true_or, eq_self]
  exact four_of_noncrossing hc ⟨pq,pr,ps,qr,qs,rs⟩ hn

theorem Distinct.covers (hd : Distinct c p q r s) (t : Color) :
    t = c p ∨ t = c q ∨ t = c r ∨ t = c s := by
  apply Classical.byContradiction
  intro h
  have hnot : t ∉ [c p,c q,c r,c s] := by simpa using h
  obtain ⟨pq,pr,ps,qr,qs,rs⟩ := hd
  have unique : [c p,c q,c r,c s].Nodup := by simp [pq,pr,ps,qr,qs,rs]
  have five := List.nodup_cons.mpr ⟨hnot,unique⟩
  have sub : [t,c p,c q,c r,c s] ⊆ palette := fun _ _ => palette_all _
  exact False.elim (Nat.not_succ_le_self 4 (five.length_le_of_subset sub))

/-! ## 五边界 A B A C D。一次选定同一对颜色，必要时可交换多个分量。 -/

theorem Walk.begins {ok : V → Prop} (w : Walk E ok x y) : ok x := by
  induction w with
  | start h => exact h
  | step _ _ _ ih => exact ih

theorem Walk.append {ok : V → Prop} {z : V}
    (u : Walk E ok x y) (v : Walk E ok y z) : Walk E ok x z := by
  induction v with
  | start => exact u
  | step _ e h ih => exact ih.step e h

theorem reverse_link (w : Link E c a b x y) : Link E c b a y x := by
  induction w with
  | start h => exact Walk.start (Or.symm h)
  | step u e h ih =>
    exact ((Walk.start (E := E) (ok := Two c b a) (Or.symm h)).step e.symm (Or.symm u.ends)).append ih

/-- 有一对边界点可以经二色路联系起来。 -/
def Block (E : V → V → Prop) (c : V → Color) (N : V → Prop) (a b : Color) : Prop :=
  ∃ x y, N x ∧ N y ∧ c x = a ∧ c y = b ∧ Link E c a b x y

theorem Block.reverse (h : Block E c N a b) : Block E c N b a := by
  obtain ⟨u,v,nu,nv,au,bv,w⟩ := h
  exact ⟨v,u,nv,nu,bv,au,reverse_link w⟩

theorem block_edge (nx : N x) (ny : N y) (e : Adj E x y) :
    Block E c N (c x) (c y) :=
  ⟨x,y,nx,ny,rfl,rfl,(Walk.start (E := E) (ok := Two c (c x) (c y)) (Or.inl rfl)).step e (Or.inr rfl)⟩

/-- 给定这个边界，是否能选一对不同的颜色，经一次分量集换位腾出前者。 -/
def CanFree (E : V → V → Prop) (c : V → Color) (N : V → Prop) : Prop :=
  ∃ a b, a ≠ b ∧ Free E c N a b

theorem CanFree.fill (h : CanFree E c N) (hc : Proper E c) : Fillable E N := by
  obtain ⟨_,_,_,f⟩ := h
  exact f.fill hc

def FiveN (p q r s t : V) (x : V) : Prop := FourN p q s t x ∨ x = r

structure Rim (E : V → V → Prop) (p q r s t : V) : Prop where
  pq : Adj E p q
  qr : Adj E q r
  rs : Adj E r s
  st : Adj E s t
  tp : Adj E t p

theorem five_free_of_break (hd : Distinct c p q s t) (same : c r = c p)
    (stop : (¬ Link E c (c q) (c s) q s) ∨ (¬ Link E c (c q) (c t) q t)) :
    CanFree E c (FiveN p q r s t) := by
  have once : ∀ z, FourN p q s t z → c p ≠ c z →
      ∀ u, FiveN p q r s t u → c u = c z → u = z := by
    rintro z hz nz u (hu|rfl) e
    · exact hd.injective u z hu hz e
    · exact (nz (same.symm.trans e)).elim
  have oq := once q (.inr (.inl rfl)) hd.pq
  have os := once s (.inr (.inr (.inl rfl))) hd.pr
  have ot := once t (.inr (.inr (.inr rfl))) hd.ps
  rcases stop with ns | nt
  · refine ⟨_, _, hd.qr, (free_iff_no_link hd.qr).mpr ?_⟩
    intro u v nu nv eu ev
    rw [oq u nu eu, os v nv ev]
    exact ns
  · refine ⟨_, _, hd.qs, (free_iff_no_link hd.qs).mpr ?_⟩
    intro u v nu nv eu ev
    rw [oq u nu eu, ot v nv ev]
    exact nt

theorem five_of_two_breaks (hc : Proper E c) (hd : Distinct c p q s t)
    (same : c r = c p)
    (stop : (¬ Link E c (c q) (c s) q s) ∨ (¬ Link E c (c q) (c t) q t)) :
    Fillable E (FiveN p q r s t) :=
  (five_free_of_break hd same stop).fill hc

/-- 如果两条缺少的色对也通过二色路相接，六对颜色全有阻挡。 -/
theorem five_all_blocked (rim : Rim E p q r s t) (hd : Distinct c p q s t)
    (same : c r = c p) (qs : Link E c (c q) (c s) q s)
    (qt : Link E c (c q) (c t) q t) (hab : a ≠ b) :
    Block E c (FiveN p q r s t) a b := by
  let N := FiveN p q r s t
  have hp : N p := .inl (.inl rfl)
  have hq : N q := .inl (.inr (.inl rfl))
  have hr : N r := .inr rfl
  have hs : N s := .inl (.inr (.inr (.inl rfl)))
  have ht : N t := .inl (.inr (.inr (.inr rfl)))
  have pq := block_edge (c := c) hp hq rim.pq
  have ps := block_edge (c := c) hr hs rim.rs
  rw [same] at ps
  have pt := (block_edge (c := c) ht hp rim.tp).reverse
  have qs' : Block E c N (c q) (c s) := ⟨q,s,hq,hs,rfl,rfl,qs⟩
  have qt' : Block E c N (c q) (c t) := ⟨q,t,hq,ht,rfl,rfl,qt⟩
  have st := block_edge (c := c) hs ht rim.st
  rcases hd.covers a with rfl|rfl|rfl|rfl <;> rcases hd.covers b with rfl|rfl|rfl|rfl
  · exact (hab rfl).elim
  · exact pq
  · exact ps
  · exact pt
  · exact pq.reverse
  · exact (hab rfl).elim
  · exact qs'
  · exact qt'
  · exact ps.reverse
  · exact qs'.reverse
  · exact (hab rfl).elim
  · exact st
  · exact pt.reverse
  · exact qt'.reverse
  · exact st.reverse
  · exact (hab rfl).elim

/-- 五边界 A B A C D 的完整单步判据。两条关键路共用 B，不能用交替端点论证
    排除它们同时存在。结论不评价在别的旧着色下，或者多步之后，能否补中心。 -/
theorem five_free_iff (rim : Rim E p q r s t) (hd : Distinct c p q s t)
    (same : c r = c p) :
    CanFree E c (FiveN p q r s t) ↔
    (¬ Link E c (c q) (c s) q s) ∨ (¬ Link E c (c q) (c t) q t) := by
  refine ⟨?_, five_free_of_break hd same⟩
  rintro ⟨a,b,hab,free⟩
  by_cases qs : Link E c (c q) (c s) q s
  · right
    intro qt
    obtain ⟨x,y,nx,ny,ax,by',w⟩ := five_all_blocked rim hd same qs qt hab
    exact (free_iff_no_link hab).mp free x y nx ny ax by' w
  · exact .inl qs

end Xinghan.Kempe
