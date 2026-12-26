import Boundary
import Kempe

/-!
# 从整体四色降到边界上能否同时复用两次
顶点类型不随缩边改变。不再使用的名字留作孤立点。
所有具体问题只有有限条非孤立顶点，用无重复的支撑表覆盖。
-/

namespace Xinghan.Reduction

open Xinghan.Boundary (Color Proper Colorable)

variable {V : Type}

structure Graph (V : Type) where
  edge : V → V → Prop
  symm : ∀ {x y}, edge x y → edge y x
  irr : ∀ x, ¬ edge x x

variable {G H J : Graph V} {s t : List V} {v a b : V}

def Supports (G : Graph V) (s : List V) : Prop :=
  s.Nodup ∧ ∀ x y, G.edge x y → x ∈ s ∧ y ∈ s

def Rim (G : Graph V) (v : V) (t : List V) : Prop :=
  t.Nodup ∧ ∀ x, x ∈ t ↔ G.edge v x

def cut (G : Graph V) (v : V) : Graph V where
  edge x y := G.edge x y ∧ x ≠ v ∧ y ≠ v
  symm h := ⟨G.symm h.1, h.2.2, h.2.1⟩
  irr x h := G.irr x h.1

/-- 只保留端点像不同的边，重边自动合并。 -/
def image (G : Graph V) (f : V → V) : Graph V where
  edge x y := x ≠ y ∧ ∃ u w, G.edge u w ∧ f u = x ∧ f w = y
  symm h := by
    obtain ⟨ne, u, w, e, p, q⟩ := h
    exact ⟨Ne.symm ne, w, u, G.symm e, q, p⟩
  irr _ h := h.1 rfl

noncomputable def rename (x y z : V) : V := by
  classical
  exact if z = x then y else z

theorem rename_at (x y : V) : rename x y x = y := by simp [rename]
theorem rename_off {x y z : V} (h : z ≠ x) : rename x y z = z := by simp [rename, h]

/-- 可删边、可沿真实边缩点，不能随意合并两个非相邻点。 -/
inductive Minor : Graph V → Graph V → Prop where
  | sub {G H : Graph V} (h : ∀ x y, H.edge x y → G.edge x y) : Minor G H
  | contract {G : Graph V} {x y : V} (e : G.edge x y) : Minor G (image G (rename x y))
  | trans {G H J : Graph V} (a : Minor G H) (b : Minor H J) : Minor G J

theorem selfMinor (G : Graph V) : Minor G G := .sub (fun _ _ e => e)
theorem cutMinor (G : Graph V) (v : V) : Minor G (cut G v) := .sub (fun _ _ e => e.1)

/-- 五个两两相邻的顶点，不要求诱导。 -/
def K5 (G : Graph V) : Prop :=
  ∃ xs : List V, xs.length = 5 ∧ xs.Pairwise G.edge

def K33 (G : Graph V) : Prop :=
  ∃ l r : List V, l.length = 3 ∧ r.length = 3 ∧ l.Nodup ∧ r.Nodup ∧
    ∀ x y, x ∈ l → y ∈ r → G.edge x y

/-- 取 Wagner 的禁子式表述。与拓扑平面性的等价不在此工程内证明。 -/
def Planar (G : Graph V) : Prop := ∀ H, Minor G H → ¬ K5 H ∧ ¬ K33 H

theorem planarMinor (p : Planar G) (m : Minor G H) : Planar H :=
  fun J h => p J (.trans m h)

/-- 在删中心图中，强行让两个不相邻的邻点同色。 -/
noncomputable def fuse (G : Graph V) (v a b : V) :=
  image (cut G v) (rename b a)

/-- 先缩 v 到 a，再缩 b 到 a，最后删除继承自 v 的多余边。 -/
theorem fuseMinor (va : G.edge v a) (vb : G.edge v b) (ab : a ≠ b) :
    Minor G (fuse G v a b) := by
  have bv : b ≠ v := fun h => G.irr v (h ▸ vb)
  have link : (image G (rename v a)).edge b a :=
    ⟨Ne.symm ab, b, v, G.symm vb, rename_off bv, rename_at v a⟩
  refine .trans (.contract va) (.trans (.contract link) (.sub ?_))
  rintro x y ⟨ne, u, w, ⟨e, hu, hw⟩, p, q⟩
  have uw : u ≠ w := by rintro rfl; exact G.irr _ e
  exact ⟨ne, u, w, ⟨uw, u, w, e, rename_off hu, rename_off hw⟩, p, q⟩

theorem image_support (hs : Supports G s) (ha : a ∈ s) :
    Supports (image G (rename b a)) s := by
  have keep (x) (hx : x ∈ s) : rename b a x ∈ s := by
    by_cases h : x = b
    · rw [h, rename_at]; exact ha
    · rw [rename_off h]; exact hx
  refine ⟨hs.1, ?_⟩
  rintro _ _ ⟨_, u, w, e, rfl, rfl⟩
  exact ⟨keep _ (hs.2 _ _ e).1, keep _ (hs.2 _ _ e).2⟩

theorem cut_support [DecidableEq V] (hs : Supports G s) :
    Supports (cut G v) (s.erase v) := by
  refine ⟨hs.1.erase _, ?_⟩
  rintro x y ⟨e, hx, hy⟩
  exact ⟨(List.mem_erase_of_ne hx).mpr (hs.2 x y e).1,
    (List.mem_erase_of_ne hy).mpr (hs.2 x y e).2⟩

def Legal {A : Type} (G : Graph V) (c : V → A) := ∀ x y, G.edge x y → c x ≠ c y

def Painted (G : Graph V) (A : Type) : Prop := ∃ c : V → A, Legal G c

theorem pull_any {A : Type} (ab : ¬ G.edge a b) (col : Painted (fuse G v a b) A) :
    ∃ c : V → A, Legal (cut G v) c ∧ c a = c b := by
  obtain ⟨c, hc⟩ := col
  refine ⟨fun x => c (rename b a x), ?_, ?_⟩
  · intro x y e
    apply hc
    refine ⟨?_, x, y, e, rfl, rfl⟩
    by_cases hx : x = b
    · subst x
      have hy : y ≠ b := by rintro rfl; exact G.irr _ e.1
      rw [rename_at, rename_off hy]
      intro h
      exact ab (h.symm ▸ G.symm e.1)
    · rw [rename_off hx]
      by_cases hy : y = b
      · subst y
        rw [rename_at]
        intro h
        exact ab (h ▸ e.1)
      · rw [rename_off hy]
        rintro rfl
        exact G.irr _ e.1
  · change c (rename b a a) = c (rename b a b)
    rw [rename_at]
    by_cases h : a = b
    · subst b; rw [rename_at]
    · rw [rename_off h]

theorem pull_fuse (ab : ¬ G.edge a b) (col : Colorable (fuse G v a b).edge) :
    ∃ c, Proper (cut G v).edge c ∧ c a = c b :=
  pull_any (v := v) (A := Color) ab col

theorem restore_any {A : Type} {c : V → A} (hc : Legal (cut G v) c)
    {k : A} (hole : ∀ x, G.edge v x → c x ≠ k) : Painted G A := by
  classical
  refine ⟨fun x => if x = v then k else c x, ?_⟩
  intro x y e
  by_cases hx : x = v
  · subst x
    have hy : y ≠ v := by rintro rfl; exact G.irr _ e
    simpa [hy] using Ne.symm (hole _ e)
  by_cases hy : y = v
  · subst y
    simpa [hx] using hole _ (G.symm e)
  simpa [hx, hy] using hc x y ⟨e, hx, hy⟩

theorem restore {c : V → Color} (hc : Proper (cut G v).edge c)
    {k : Color} (hole : ∀ x, G.edge v x → c x ≠ k) : Colorable G.edge :=
  restore_any (v := v) hc hole

/-- 反例中选支撑最短的子式。这里没有假设反例存在。 -/
structure Critical (G : Graph V) (s : List V) : Prop where
  supp : Supports G s
  bad : ¬ Colorable G.edge
  smaller : ∀ H t, Minor G H → Supports H t → t.length < s.length → Colorable H.edge

theorem minimal (hs : Supports G s) (bad : ¬ Colorable G.edge) :
    ∃ H t, Minor G H ∧ Critical H t := by
  classical
  suffices aux : ∀ n : Nat, ∀ (G : Graph V) (s : List V), s.length = n →
      Supports G s → ¬ Colorable G.edge → ∃ H t, Minor G H ∧ Critical H t from
    aux s.length G s rfl hs bad
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G s len hs bad
    by_cases h : ∃ H t, Minor G H ∧ Supports H t ∧ t.length < s.length ∧ ¬ Colorable H.edge
    · obtain ⟨H,t,m,ht,lt,hb⟩ := h
      obtain ⟨J,u,m',hu⟩ := ih t.length (len ▸ lt) H t rfl ht hb
      exact ⟨J,u,.trans m m',hu⟩
    · exact ⟨G,s,selfMinor G,hs,bad,fun H t m ht lt =>
        Classical.byContradiction (fun hb => h ⟨H,t,m,ht,lt,hb⟩)⟩

theorem Critical.nonempty (h : Critical G s) : s ≠ [] := by
  intro he
  apply h.bad
  refine ⟨fun _ => (false,false), fun x y e => ?_⟩
  have := (h.supp.2 x y e).1
  simp [he] at this

theorem Critical.deleted (h : Critical G s) (hv : v ∈ s) :
    Colorable (cut G v).edge := by
  classical
  apply h.smaller _ (s.erase v) (cutMinor G v) (cut_support h.supp)
  rw [List.length_erase_of_mem hv]
  have := List.length_pos_of_mem hv
  omega

/-- 每一对非邻接的邻点都有各自的合并见证。切勿交换这里的量词。 -/
def Singles (G : Graph V) (v : V) : Prop :=
  ∀ a b, G.edge v a → G.edge v b → a ≠ b → ¬ G.edge a b →
    ∃ c, Proper (cut G v).edge c ∧ c a = c b

theorem Critical.singles (h : Critical G s) (v : V) : Singles G v := by
  classical
  intro a b va vb ab gap
  have av : a ≠ v := by rintro rfl; exact G.irr _ va
  obtain ⟨hv, ha⟩ := h.supp.2 v a va
  apply pull_fuse gap
  apply h.smaller _ (s.erase v) (fuseMinor va vb ab)
  · exact image_support (cut_support h.supp) ((List.mem_erase_of_ne av).mpr ha)
  · rw [List.length_erase_of_mem hv]
    have := List.length_pos_of_mem hv
    omega

/-- 不需作平面图分类，颜色域只有两个布尔位。 -/
def palette : List Color := [(false,false),(false,true),(true,false),(true,true)]

theorem allColors (k : Color) : k ∈ palette := by
  rcases k with ⟨p,q⟩
  cases p <;> cases q <;> simp [palette]

theorem palette_nd : palette.Nodup := by simp [palette]

theorem Critical.saturated (h : Critical G s) {c : V → Color}
    (hc : Proper (cut G v).edge c) (k : Color) :
    ∃ x, G.edge v x ∧ c x = k := by
  apply Classical.byContradiction
  intro nope
  exact h.bad (restore hc (k := k) (fun x ex he => nope ⟨x,ex,he⟩))

theorem Critical.covers (h : Critical G s) {c : V → Color}
    (hc : Proper (cut G v).edge c) (ht : Rim G v t) : palette ⊆ t.map c := by
  intro k _
  obtain ⟨x,ex,hx⟩ := h.saturated hc k
  exact List.mem_map.mpr ⟨x,(ht.2 x).mpr ex,hx⟩

/-- 同色重复项去掉其中一个，仍然覆盖原来的所有颜色。 -/
theorem keep_cover [DecidableEq V] {c : V → Color}
    (h : palette ⊆ t.map c) (hb : b ∈ t) (ab : a ≠ b) (eq : c a = c b) :
    palette ⊆ (t.erase a).map c := by
  intro k hk
  obtain ⟨x, hx, ex⟩ := List.mem_map.mp (h hk)
  apply List.mem_map.mpr
  by_cases ha : x = a
  · subst x
    exact ⟨b, (List.mem_erase_of_ne (Ne.symm ab)).mpr hb, eq.symm.trans ex⟩
  · exact ⟨x, (List.mem_erase_of_ne ha).mpr hx, ex⟩

theorem four_slots {c : V → Color} (h : palette ⊆ t.map c) : 4 ≤ t.length := by
  have z := palette_nd.length_le_of_subset h
  rw [List.length_map] at z
  exact z

/-- 用齐四色且保留一次重复时，至少需要五个槽位。 -/
theorem fifth_slot {c : V → Color} (m : palette ⊆ t.map c)
    (ha : a ∈ t) (hb : b ∈ t) (ab : a ≠ b) (eq : c a = c b) : 5 ≤ t.length := by
  classical
  have bound := four_slots (keep_cover m hb ab eq)
  rw [List.length_erase_of_mem ha] at bound
  omega

theorem Critical.min_five (h : Critical G s) (p : ¬ K5 G)
    (hv : v ∈ s) (ht : Rim G v t) : 5 ≤ t.length := by
  obtain ⟨c,hc⟩ := h.deleted hv
  have lo := four_slots (h.covers hc ht)
  apply Classical.byContradiction
  intro small
  have clique : t.Pairwise G.edge := by
    apply List.Pairwise.imp_of_mem _ ht.1
    intro x y hx hy ne
    apply Classical.byContradiction
    intro gap
    obtain ⟨d,hd,eq⟩ := h.singles v x y ((ht.2 x).mp hx) ((ht.2 y).mp hy) ne gap
    exact small (fifth_slot (h.covers hd ht) hx hy ne eq)
  apply p
  exact ⟨v :: t, by simp; omega, List.pairwise_cons.mpr ⟨fun x hx => (ht.2 x).mp hx, clique⟩⟩

/-- 同时兑现两对不同的复用要求。允许两对共享一个顶点。 -/
def DoubleUse (G : Graph V) (v : V) : Prop :=
  ∃ (c : V → Color) (a b x y : V), Proper (cut G v).edge c ∧
    G.edge v a ∧ G.edge v b ∧ G.edge v x ∧ G.edge v y ∧
    a ≠ b ∧ x ≠ y ∧ x ≠ a ∧ y ≠ a ∧ c a = c b ∧ c x = c y

theorem Critical.no_double (h : Critical G s) (ht : Rim G v t) (len : t.length ≤ 5) :
    ¬ DoubleUse G v := by
  classical
  rintro ⟨c,a,b,x,y,hc,ha,hb,hx,hy,ab,xy,xa,ya,e₁,e₂⟩
  have m := keep_cover (h.covers hc ht) ((ht.2 b).mpr hb) ab e₁
  have u := fifth_slot m ((List.mem_erase_of_ne xa).mpr ((ht.2 x).mpr hx))
    ((List.mem_erase_of_ne ya).mpr ((ht.2 y).mpr hy)) xy e₂
  rw [List.length_erase_of_mem ((ht.2 a).mpr ha)] at u
  omega

/-- 一切可行删点着色，每两色都必须在边界之间留下一条该双色路。 -/
def AllLinked (G : Graph V) (v : V) : Prop :=
  ∀ c, Proper (cut G v).edge c → ∀ a b : Color, a ≠ b →
    ∃ x y, G.edge v x ∧ G.edge v y ∧ c x = a ∧ c y = b ∧
      Kempe.Link (cut G v).edge c a b x y

theorem Critical.linked (h : Critical G s) (v : V) : AllLinked G v := by
  intro c hc a b ab
  apply Classical.byContradiction
  intro no
  have f : Kempe.Free (cut G v).edge c (G.edge v) a b := by
    apply (Kempe.free_iff_no_link ab).mpr
    exact fun x y hx hy ex ey link => no ⟨x,y,hx,hy,ex,ey,link⟩
  obtain ⟨U,closed,missing⟩ := f
  have kp : Kempe.Proper (cut G v).edge c := fun {_ _} e => hc _ _ e
  have ok := Kempe.swap_proper kp closed
  exact h.bad (restore (fun _ _ e => ok e) missing)

end Xinghan.Reduction
