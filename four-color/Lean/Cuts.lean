import Reduction
import Lock

/-!
# 固定一位以后，另一位还能怎样改变

把四个色名分成两个二元组，共有横、纵、奇偶三种无向分组。
在同一张底图上比较两份着色。以下连通性只取自旧着色。
-/
namespace Xinghan.Cuts

open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj Block Link Missing)

variable {V : Type} {E : V → V → Prop} {N : V → Prop}
  {c d : V → Color} {x y : V} {a b : Color}

inductive Axis where
  | first | second | parity

/-- 变换后的第一位表示分组，第二位区分组内的两色。三种坐标变换均自逆。 -/
def encode : Axis → Color → Color
  | .first, z => z
  | .second, z => (z.2,z.1)
  | .parity, z => (z.1 ^^ z.2,z.2)

def side (i : Axis) (z : Color) := (encode i z).1
def fine (i : Axis) (z : Color) := (encode i z).2

theorem undo (i : Axis) (z : Color) : encode i (encode i z) = z := by
  cases i <;> simp [encode]

theorem two_bits (i : Axis) (s : side i a = side i b) (t : fine i a = fine i b) :
    a = b :=
  (undo i a).symm.trans ((congrArg (encode i) (Prod.ext s t)).trans (undo i b))

theorem side_code (i : Axis) (u v : Bool) : side i (encode i (u,v)) = u :=
  congrArg Prod.fst (undo i (u,v))

theorem fine_code (i : Axis) (u v : Bool) : fine i (encode i (u,v)) = v :=
  congrArg Prod.snd (undo i (u,v))

/-- 三个匹配各自对应的非零边差。 -/
def label : Axis → Color
  | .first => (false,true)
  | .second => (true,false)
  | .parity => (true,true)

def diff (x y : Color) : Color := (x.1 ^^ y.1,x.2 ^^ y.2)

theorem diff_zero : diff a b = (false,false) ↔ a = b := by
  constructor
  · intro h
    have first : (a.1 ^^ b.1) = false := congrArg Prod.fst h
    have second : (a.2 ^^ b.2) = false := congrArg Prod.snd h
    exact Prod.ext (Bool.xor_left_inj.mp (first.trans (Bool.xor_self _).symm))
      (Bool.xor_left_inj.mp (second.trans (Bool.xor_self _).symm))
  · rintro rfl
    simp [diff]

theorem encode_diff (i : Axis) (a b : Color) :
    encode i (diff a b) = diff (encode i a) (encode i b) := by
  cases i with
  | first | second => rfl
  | parity =>
    apply Prod.ext
    · exact (Bool.xor_assoc a.1 b.1 (a.2 ^^ b.2)).trans
        ((congrArg (fun y => a.1 ^^ y) (Bool.xor_left_comm b.1 a.2 b.2)).trans
          (Bool.xor_assoc a.1 a.2 (b.1 ^^ b.2)).symm)
    · rfl

theorem same_iff_label (i : Axis) (ne : a ≠ b) :
    side i a = side i b ↔ diff a b = label i := by
  have lab : encode i (label i) = (false,true) := by cases i <;> rfl
  constructor
  · intro same
    have other : fine i a ≠ fine i b := fun h => ne (two_bits i same h)
    have target : encode i (diff a b) = encode i (label i) := by
      rw [encode_diff,lab]
      change (side i a ^^ side i b, fine i a ^^ fine i b) = (false,true)
      rw [same,Bool.eq_not_of_ne other]
      simp
    exact (undo i _).symm.trans ((congrArg (encode i) target).trans (undo i _))
  · intro he
    have h := encode_diff i a b
    rw [he,lab] at h
    have z : (side i a ^^ side i b) = false := congrArg Prod.fst h.symm
    exact Bool.xor_left_inj.mp (z.trans (Bool.xor_self _).symm)

theorem edge_axis (ne : a ≠ b) :
    ∃ i, side i a = side i b ∧ ∀ j, side j a = side j b → j = i := by
  let key := fun z : Color => if z.1 then (if z.2 then Axis.parity else .second) else .first
  have decode (i : Axis) : key (label i) = i := by cases i <;> rfl
  have nz := mt diff_zero.mp ne
  have enc : diff a b = label (key (diff a b)) := by
    generalize diff a b = z at nz ⊢
    obtain ⟨x,y⟩ := z
    cases x <;> cases y <;> first | rfl | exact False.elim (nz rfl)
  refine ⟨_,(same_iff_label _ ne).mpr enc,?_⟩
  intro j hj
  rw [(same_iff_label j ne).mp hj,decode]

def BipartiteSide (E : V → V → Prop) (g : V → Bool) (s : Bool) : Prop :=
  ∃ h : V → Bool, ∀ x y, E x y → g x = s → g y = s → h x ≠ h y

/-- 先把分组 g 固定，两个诱导子图可以独立地放上第二位。 -/
theorem fixed_group_iff (E : V → V → Prop) (g : V → Bool) (i : Axis) :
    (∃ c, Proper E c ∧ ∀ x, side i (c x) = g x) ↔
      BipartiteSide E g false ∧ BipartiteSide E g true := by
  constructor
  · rintro ⟨u,hu,eq⟩
    have both (s : Bool) : BipartiteSide E g s := by
      refine ⟨fun x => fine i (u x),?_⟩
      intro x y e ex ey same
      exact hu x y e (two_bits i (by rw [eq,eq,ex,ey]) same)
    exact ⟨both false,both true⟩
  · rintro ⟨⟨l,hl⟩,⟨r,hr⟩⟩
    let h := fun x => if g x then r x else l x
    refine ⟨fun x => encode i (g x,h x),?_,fun _ => side_code _ _ _⟩
    intro x y e same
    have left := congrArg (side i) same
    have right := congrArg (fine i) same
    simp only [side_code] at left
    simp only [fine_code] at right
    cases hx : g x with
    | false =>
      have hy := left.symm.trans hx
      exact hl x y e hx hy (by simpa [h,hx,hy] using right)
    | true =>
      have hy := left.symm.trans hx
      exact hr x y e hx hy (by simpa [h,hx,hy] using right)

theorem four_iff_partition (E : V → V → Prop) :
    Colorable E ↔ ∃ g, BipartiteSide E g false ∧ BipartiteSide E g true := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨_,(fixed_group_iff E _ .first).mp ⟨u,hu,fun _ => rfl⟩⟩
  · rintro ⟨g,hg⟩
    obtain ⟨u,hu,_⟩ := (fixed_group_iff E g .first).mpr hg
    exact ⟨u,hu⟩

/-- 参数在每个同组连通分量上恒定。不同分量之间无约束。 -/
def OnComponents (E : V → V → Prop) (g u : V → Bool) : Prop :=
  ∀ ⦃s x y⦄, Walk E (fun z => g z = s) x y → u x = u y

def Delta (i j : Axis) (c d : V → Color) (x : V) : Bool :=
  fine i (c x) ^^ fine j (d x)

def Repaint (i : Axis) (c : V → Color) (u : V → Bool) (x : V) : Color :=
  encode i (side i (c x),fine i (c x) ^^ u x)

theorem toggle_twice (x y : Bool) : (x ^^ (x ^^ y)) = y := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

theorem both_differ {u v s t : Bool} (a : u ≠ v) (b : s ≠ t) :
    (u ^^ s) = (v ^^ t) := by
  rw [Bool.eq_not_of_ne a, Bool.eq_not_of_ne b]
  simp

theorem proper_adj (hc : Proper E c) (e : Adj E x y) : c x ≠ c y :=
  e.elim (hc x y) (fun h => Ne.symm (hc y x h))

/-- 仅需旧分组内每条边的两端，在新分组中仍然同组。 -/
def Keeps (E : V → V → Prop) (g h : V → Bool) : Prop :=
  ∀ x y, E x y → g x = g y → h x = h y

theorem on_components_of_keeps (hc : Proper E c) (hd : Proper E d) (i j : Axis)
    (keep : Keeps E (side i ∘ c) (side j ∘ d)) :
    OnComponents E (side i ∘ c) (Delta i j c d) := by
  intro s x y w
  induction w with
  | start => rfl
  | @step y z prev e hz ih =>
    have co : side i (c y) = side i (c z) := prev.ends.trans hz.symm
    have cn : side j (d y) = side j (d z) :=
      e.elim (fun a => keep y z a co) (fun a => (keep z y a co.symm).symm)
    exact ih.trans (both_differ (fun q => proper_adj hc e (two_bits i co q))
      (fun q => proper_adj hd e (two_bits j cn q)))

theorem legal_repaint (hc : Proper E c) {i : Axis} {u : V → Bool}
    (h : OnComponents E (side i ∘ c) u) : Proper E (Repaint i c u) := by
  intro x y e eq
  have s := congrArg (side i) eq
  have t := congrArg (fine i) eq
  simp only [Repaint,side_code] at s
  simp only [Repaint,fine_code] at t
  have ux : u x = u y :=
    h (s := side i (c x))
      ((Walk.start (E := E) (ok := fun z => side i (c z) = side i (c x)) rfl).step (.inl e) s.symm)
  rw [ux] at t
  exact hc x y e (two_bits i s (Bool.xor_left_inj.mp t))

theorem recover_mask (i : Axis) (c : V → Color) (u : V → Bool) :
    Delta i i c (Repaint i c u) = u := by
  funext x
  rw [Delta, Repaint, fine_code, toggle_twice]

/-- 固定分组的全部合法着色恰好由这些独立翻转构成，参数唯一。 -/
theorem all_freedom (hc : Proper E c) (i : Axis) (d : V → Color) :
    (Proper E d ∧ ∀ x, side i (c x) = side i (d x)) ↔
      ∃ u, OnComponents E (side i ∘ c) u ∧ Repaint i c u = d ∧
        ∀ v, Repaint i c v = d → v = u := by
  constructor
  · rintro ⟨hd,hs⟩
    have keep : Keeps E (side i ∘ c) (side i ∘ d) :=
      fun x y _ e => (hs x).symm.trans (e.trans (hs y))
    refine ⟨Delta i i c d,on_components_of_keeps hc hd i i keep,?_,?_⟩
    · funext x
      rw [Repaint,Delta,toggle_twice,hs x]
      exact undo i (d x)
    · intro v e
      rw [← e,recover_mask]
  · rintro ⟨u,h,rfl,_⟩
    exact ⟨legal_repaint hc h,fun x => (side_code i _ _).symm⟩

/-! ## 只对一份着色提出六对连通要求 -/

def Six (E : V → V → Prop) (N : V → Prop) (c : V → Color) : Prop :=
  ∀ a b, a ≠ b → Block E c N a b

theorem six_of_all {G : Reduction.Graph V} {v : V} (h : Reduction.AllLinked G v)
    (hc : Proper (Reduction.cut G v).edge c) :
    Six (Reduction.cut G v).edge (G.edge v) c :=
  h c hc

theorem side_walk (i : Axis) (h : Link E c a b x y)
    (e : side i a = side i b) : Walk E (fun z => side i (c z) = side i a) x y := by
  have same : ∀ z, Kempe.Two c a b z → side i (c z) = side i a := by
    rintro z (ha | hb)
    · rw [ha]
    · rw [hb,e]
  induction h with
  | start hz => exact .start (same _ hz)
  | step _ edge hz ih => exact ih.step edge (same _ hz)

theorem kept_walk {g u : V → Bool} {s : Bool} (keep : Keeps E g u)
    (h : Walk E (fun z => g z = s) x y) : u x = u y := by
  induction h with
  | start => rfl
  | @step y z prev e hz ih =>
    have co : g y = g z := prev.ends.trans hz.symm
    exact ih.trans (e.elim (fun a => keep _ _ a co) (fun a => (keep _ _ a co.symm).symm))

/-- 一条旧双色路的端点原先异色。在新分组里，只要保住所有原来的组内边，
    这条路仍迫使两端同组异色。 -/
theorem old_link_forces (hc : Proper E c) (hd : Proper E d) (i j : Axis)
    (keep : Keeps E (side i ∘ c) (side j ∘ d)) (h : Link E c a b x y)
    (e : side i a = side i b) (ab : a ≠ b) (hx : c x = a) (hy : c y = b) :
    side j (d x) = side j (d y) ∧ fine j (d x) ≠ fine j (d y) := by
  have w := side_walk i h e
  have aligned := kept_walk keep w
  refine ⟨aligned,?_⟩
  intro eq
  have z := on_components_of_keeps hc hd i j keep w
  unfold Delta at z
  rw [eq,hx,hy] at z
  exact ab (two_bits i e (Bool.xor_left_inj.mp z))

/-- 在除一个色名之外的边界位置上，对齐后两组读数相同。
    t 允许整体翻面。单次比较只需三个色类充当方向参照。 -/
def AlignedExcept (N : V → Prop) (c d : V → Color) (i j : Axis) (a : Color)
    (t : Bool) : Prop :=
  ∀ x, N x → c x ≠ a → (side i (c x) ^^ side j (d x)) = t

theorem covers_if_aligned (hc : Proper E c) (hd : Proper E d) (six : Six E N c)
    (i j : Axis) (keep : Keeps E (side i ∘ c) (side j ∘ d))
    {exception : Color} {t : Bool} (align : AlignedExcept N c d i j exception t)
    (k : Color) : ∃ x, N x ∧ d x = k := by
  let s := t ^^ side j k
  let a := encode i (s,false)
  let b := encode i (s,true)
  have ab : a ≠ b := by
    intro h
    have bad : false = true :=
      (fine_code i s false).symm.trans ((congrArg (fine i) h).trans (fine_code i s true))
    cases bad
  obtain ⟨x,y,nx,ny,hx,hy,path⟩ := six a b ab
  have same : side i a = side i b := (side_code i s false).trans (side_code i s true).symm
  obtain ⟨sideEq,fineNe⟩ := old_link_forces hc hd i j keep path same ab hx hy
  have turn : (s ^^ side j (d x)) = t := by
    by_cases ha : a = exception
    · have hb : c y ≠ exception := fun h => ab ((ha.trans h.symm).trans hy)
      have q := align y ny hb
      rw [hy,show side i b = s from side_code i s true,← sideEq] at q
      exact q
    · have q := align x nx (fun h => ha (hx.symm.trans h))
      rw [hx,show side i a = s from side_code i s false] at q
      exact q
  have sx : side j (d x) = side j k := by
    have h : (s ^^ side j k) = t := by simp [s]
    exact Bool.xor_right_inj.mp (turn.trans h.symm)
  by_cases fx : fine j (d x) = fine j k
  · exact ⟨x,nx,two_bits j sx fx⟩
  · refine ⟨y,ny,two_bits j (sideEq.symm.trans sx) ?_⟩
    exact (Bool.eq_not_of_ne fineNe.symm).trans (Bool.eq_not_of_ne (Ne.symm fx)).symm

/-- 特例：固定一位再怎样改变另一位也腾不出颜色。 -/
theorem fixed_bit_blocked (hc : Proper E c) (hd : Proper E d) (six : Six E N c)
    (i j : Axis) (same : ∀ x, side i (c x) = side j (d x)) (k : Color) :
    ∃ x, N x ∧ d x = k := by
  have keep : Keeps E (side i ∘ c) (side j ∘ d) :=
    fun x y _ e => (same x).symm.trans (e.trans (same y))
  exact covers_if_aligned hc hd six i j keep (exception := k) (t := false)
    (fun x _ _ => by rw [same,Bool.xor_self]) k

/-! ## 把结论落到同一张底图的边上 -/

/-- 这个分组在旧、新着色中切中过完全相同的边，允许每个整图连通分量自行翻面。 -/
def SameCut (E : V → V → Prop) (g h : V → Bool) : Prop :=
  ∀ x y, E x y → (g x = g y ↔ h x = h y)

theorem walk_orientation {g h : V → Bool} {ok : V → Prop}
    (cut : SameCut E g h) (w : Walk E ok x y) :
    (g x ^^ h x) = (g y ^^ h y) := by
  induction w with
  | start => rfl
  | @step y z _ e _ ih =>
    have agree : g y = g z ↔ h y = h z :=
      e.elim (cut y z) (fun r => ⟨fun p => ((cut _ _ r).mp p.symm).symm,
        fun p => ((cut _ _ r).mpr p.symm).symm⟩)
    by_cases hy : g y = g z
    · rw [ih,hy,agree.mp hy]
    · exact ih.trans (both_differ hy (fun p => hy (agree.mpr p)))

/-- 除一个允许重复的色名以外，每色在边界上最多出现一次。 -/
def Pins (N : V → Prop) (c : V → Color) (a : Color) : Prop :=
  ∀ x y, N x → N y → c x ≠ a → c x = c y → x = y

theorem six_uses (six : Six E N c) (k : Color) : ∃ x, N x ∧ c x = k := by
  have ne : k ≠ (!k.1,k.2) := by
    intro eq
    have h : k.1 = !k.1 := congrArg Prod.fst eq
    simp at h
  obtain ⟨x,_,nx,_,eq,_⟩ := six _ _ ne
  exact ⟨x,nx,eq⟩

/-- 不必假设整图连通。每个单现色有唯一位置，因而双色路把它们的翻面决定绑在一起。 -/
theorem align_pins (six : Six E N c) (pins : Pins N c a)
    (i j : Axis) (cut : SameCut E (side i ∘ c) (side j ∘ d)) :
    ∃ t, AlignedExcept N c d i j a t := by
  obtain ⟨y,ny,fy⟩ := six_uses six (!a.1,a.2)
  have ya : c y ≠ a := by
    intro eq
    have h : (!a.1) = a.1 := congrArg Prod.fst (fy.symm.trans eq)
    simp at h
  refine ⟨side i (c y) ^^ side j (d y),?_⟩
  intro x nx xa
  by_cases xy : c x = c y
  · rw [pins _ _ nx ny xa xy]
  obtain ⟨u,v,nu,nv,fu,fv,path⟩ := six _ _ xy
  rw [← pins x u nx nu xa fu.symm,← pins y v ny nv ya fv.symm] at path
  exact walk_orientation cut path

/-- 对每个旧分组和每个新分组，都能指出一条同异判定改变了的真实边。
    不同分组的见证边不要求相同。 -/
theorem all_cuts_change (hc : Proper E c) (hd : Proper E d) (six : Six E N c)
    (pins : Pins N c a) {k : Color} (hole : Missing N d k) (i j : Axis) :
    ∃ x y, E x y ∧ ¬ (side i (c x) = side i (c y) ↔ side j (d x) = side j (d y)) := by
  apply Classical.byContradiction
  intro none
  have cut : SameCut E (side i ∘ c) (side j ∘ d) :=
    fun x y e => Classical.byContradiction (fun ne => none ⟨x,y,e,ne⟩)
  obtain ⟨t,align⟩ := align_pins six pins i j cut
  have keep : Keeps E (side i ∘ c) (side j ∘ d) := fun x y e => (cut x y e).mp
  obtain ⟨x,nx,eq⟩ := covers_if_aligned hc hd six i j keep align k
  exact hole x nx eq

theorem pins_five {p q r s t : V} (dist : Kempe.Distinct c p q s t)
    (same : c r = c p) : Pins (Kempe.FiveN p q r s t) c (c p) := by
  rintro x y (hx|rfl) (hy|rfl) ne eq
  · exact dist.injective _ _ hx hy eq
  · exact False.elim (ne (eq.trans same))
  · exact False.elim (ne same)
  · rfl

/-- 直接接受一个邻点列表，不要求已知其环序或连通性。 -/
theorem pins_of_length {s : List V} (cover : ∀ x, N x → x ∈ s)
    (short : s.length ≤ 5) (six : Six E N c) : ∃ a, Pins N c a := by
  classical
  have all : Reduction.palette ⊆ s.map c := by
    intro k _
    obtain ⟨x,nx,eq⟩ := six_uses six k
    exact List.mem_map.mpr ⟨x,cover _ nx,eq⟩
  by_cases twice : ∃ x y, N x ∧ N y ∧ x ≠ y ∧ c x = c y
  · obtain ⟨x,y,nx,ny,ne,eq⟩ := twice
    have small := Reduction.keep_cover all (cover _ ny) ne eq
    refine ⟨c x,?_⟩
    intro z w nz nw diff zw
    have zx : z ≠ x := fun h => diff (congrArg c h)
    have wx : w ≠ x := fun h => diff (zw.trans (congrArg c h))
    apply Classical.byContradiction
    intro neq
    have bound := Reduction.fifth_slot small
      ((List.mem_erase_of_ne zx).mpr (cover _ nz))
      ((List.mem_erase_of_ne wx).mpr (cover _ nw)) neq zw
    rw [List.length_erase_of_mem (cover _ nx)] at bound
    omega
  · exact ⟨(false,false), fun x y nx ny _ eq =>
      Classical.byContradiction (fun ne => twice ⟨x,y,nx,ny,ne,eq⟩)⟩

/-- 删点图上的具体版本。六对路只要求来自指定的旧着色 c。 -/
theorem deleted_cuts_change {G : Reduction.Graph V} {v : V} {s : List V}
    (rim : Reduction.Rim G v s) (short : s.length ≤ 5)
    (hc : Proper (Reduction.cut G v).edge c)
    (six : Six (Reduction.cut G v).edge (G.edge v) c)
    (hd : Proper (Reduction.cut G v).edge d)
    {k : Color} (hole : Missing (G.edge v) d k) (i j : Axis) :
    ∃ x y, (Reduction.cut G v).edge x y ∧
      ¬ (side i (c x) = side i (c y) ↔ side j (d x) = side j (d y)) := by
  obtain ⟨_,pins⟩ := pins_of_length (fun x => (rim.2 x).mpr) short six
  exact all_cuts_change hc hd six pins hole i j

/-! ## 四条布尔边差向量线性无关 -/

/-- 三个单现色的代表点两两有奇长双色路。若 E 上某份合法着色 d 的
    第 j 分组在所有边上都恒定，则它的第二位必须在这三个点上两两不同。 -/
theorem no_flat_axis (hc : Proper E c) (hd : Proper E d)
    (six : Six E N c) (pins : Pins N c a) (j : Axis)
    (flat : ∀ x y, E x y → side j (d x) = side j (d y)) : False := by
  have separate (x y : V) (nx : N x) (ny : N y) (xa : c x ≠ a) (ya : c y ≠ a)
      (xy : c x ≠ c y) : fine j (d x) ≠ fine j (d y) := by
    obtain ⟨i,h,_⟩ := edge_axis xy
    obtain ⟨u,v,nu,nv,eu,ev,path⟩ := six _ _ xy
    have z := (old_link_forces hc hd i j (fun u v e _ => flat u v e) path h xy eu ev).2
    rwa [← pins x u nx nu xa eu.symm,← pins y v ny nv ya ev.symm] at z
  obtain ⟨x,nx,ex⟩ := six_uses six (!a.1,a.2)
  obtain ⟨y,ny,ey⟩ := six_uses six (a.1,!a.2)
  obtain ⟨z,nz,ez⟩ := six_uses six (!a.1,!a.2)
  have xa : c x ≠ a := by rw [ex]; intro h; have := congrArg Prod.fst h; simp at this
  have ya : c y ≠ a := by rw [ey]; intro h; have := congrArg Prod.snd h; simp at this
  have za : c z ≠ a := by rw [ez]; intro h; have := congrArg Prod.fst h; simp at this
  have xy := separate x y nx ny xa ya (by simp [ex,ey])
  have xz := separate x z nx nz xa za (by simp [ex,ez])
  have yz := separate y z ny nz ya za (by simp [ey,ez])
  exact xy ((Bool.eq_not_of_ne xz).trans (Bool.eq_not_of_ne yz).symm)

/-- 两位系数与两位向量的模二点积。允许零系数。 -/
def linear (u z : Color) : Bool := (u.1 && z.1) ^^ (u.2 && z.2)

theorem linear_zero (z : Color) : linear (false,false) z = false := rfl

theorem linear_axis {u : Color} (h : u ≠ (false,false)) :
    ∃ i : Axis, ∀ z, linear u z = side i z := by
  obtain ⟨x,y⟩ := u
  cases x <;> cases y
  · exact False.elim (h rfl)
  · exact ⟨.second,fun z => by simp [linear,side,encode]⟩
  · exact ⟨.first,fun z => by simp [linear,side,encode]⟩
  · exact ⟨.parity,fun z => by simp [linear,side,encode]⟩

theorem xor_zero (p q : Bool) : (p ^^ q) = false ↔ p = q :=
  ⟨fun h => Bool.xor_left_inj.mp (h.trans (Bool.xor_self q).symm),
   fun h => h ▸ Bool.xor_self q⟩

theorem linear_edge {u : Color} {i : Axis} (h : ∀ z, linear u z = side i z)
    (x y : Color) : linear u (diff x y) = false ↔ side i x = side i y := by
  rw [h]
  have eq : side i (diff x y) = (side i x ^^ side i y) := congrArg Prod.fst (encode_diff i x y)
  rw [eq,xor_zero]

/-- 同一底图的四行边差（旧两位、新两位）在线性空间 F₂^E 中无关。
    u、v 是任意两对布尔系数。零系数情形也逐项证明。 -/
theorem independent (hc : Proper E c) (hd : Proper E d)
    (six : Six E N c) (pins : Pins N c a) {k : Color} (hole : Missing N d k)
    (u v : Color) :
    (∀ x y, E x y →
       (linear u (diff (c x) (c y)) ^^ linear v (diff (d x) (d y))) = false) ↔
      u = (false,false) ∧ v = (false,false) := by
  constructor
  · intro h
    have eq := fun x y e => (xor_zero _ _).mp (h x y e)
    by_cases hu : u = (false,false)
    · refine ⟨hu,?_⟩
      apply Classical.byContradiction
      intro hv
      obtain ⟨j,hj⟩ := linear_axis hv
      apply no_flat_axis hc hd six pins j
      intro x y e
      exact (linear_edge hj _ _).mp ((eq x y e).symm.trans (by rw [hu,linear_zero]))
    obtain ⟨i,hi⟩ := linear_axis hu
    by_cases hv : v = (false,false)
    · exfalso
      apply no_flat_axis hc hc six pins i
      intro x y e
      exact (linear_edge hi _ _).mp ((eq x y e).trans (by rw [hv,linear_zero]))
    obtain ⟨j,hj⟩ := linear_axis hv
    obtain ⟨x,y,e,changed⟩ := all_cuts_change hc hd six pins hole i j
    apply False.elim
    apply changed
    rw [← linear_edge hi,← linear_edge hj,eq x y e]
  · rintro ⟨rfl,rfl⟩ _ _ _
    rfl

/-- 完整图着色限制到同一删点图后，中心的颜色就是新的空色。 -/
theorem restored_independent {G : Reduction.Graph V} {v : V} {s : List V}
    (rim : Reduction.Rim G v s) (short : s.length ≤ 5)
    (hc : Proper (Reduction.cut G v).edge c)
    (six : Six (Reduction.cut G v).edge (G.edge v) c)
    (hd : Proper G.edge d) (u w : Color) :
    (∀ x y, (Reduction.cut G v).edge x y →
      (linear u (diff (c x) (c y)) ^^ linear w (diff (d x) (d y))) = false) ↔
      u = (false,false) ∧ w = (false,false) := by
  obtain ⟨_,pins⟩ := pins_of_length (fun x => (rim.2 x).mpr) short six
  have hd' : Proper (Reduction.cut G v).edge d := fun x y e => hd x y e.1
  have hole : Missing (G.edge v) d (d v) := fun x e => Ne.symm (hd v x e)
  exact independent hc hd' six pins hole u w

/-! ## 在同一张六顶点图上兑现假设 -/

theorem six_lock : Six Lock.RimEdge Lock.Rim Lock.old := by
  intro a b ne
  obtain ⟨x,y,hx,hy,e,fx,fy⟩ := Lock.old_touch a b ne
  rw [← fx,← fy]
  exact Kempe.block_edge hx hy (.inl e)

theorem lock_pins : Pins Lock.Rim Lock.old Lock.blue := by
  have h (v) (rv : Lock.Rim v) (ne : Lock.old v ≠ Lock.blue) :
      Lock.decode (Lock.old v) = v := by
    cases v <;> first | rfl | exact False.elim (ne rfl) | exact False.elim (rv rfl)
  intro x y rx ry nx eq
  have ny : Lock.old y ≠ Lock.blue := fun he => nx (eq.trans he)
  exact (h x rx nx).symm.trans ((congrArg Lock.decode eq).trans (h y ry ny))

theorem lock_independent (u v : Color) :
    (∀ x y, Lock.RimEdge x y →
      (linear u (diff (Lock.old x) (Lock.old y)) ^^
        linear v (diff (Lock.fresh x) (Lock.fresh y))) = false) ↔
      u = (false,false) ∧ v = (false,false) :=
  independent (fun _ _ e => Lock.old_proper e)
    (fun _ _ e => Lock.fresh_proper (.inl e)) six_lock lock_pins
    (k := Lock.fresh .hub) Lock.fresh_free u v

end Xinghan.Cuts
