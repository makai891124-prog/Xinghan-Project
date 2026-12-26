import Fiber

/-!
# 闭轨上的收支与离开闭轨的手术

增长和下降分别取非负部分。第一节对任何函数成立。第二节只给出势判据，
没有断言存在适用所有图的势。第三节另行处理实际缩边与回填。
-/
namespace Xinghan.Surgery

open Xinghan.Return (run)
open Xinghan.Reduction
open Xinghan.Fixed (Wheel State tick root index)
open Xinghan.Boundary (Proper Color Colorable)

variable {X : Type}

def rise (f : X → X) (φ : X → Nat) (z : X) : Nat → Nat
  | 0 => 0
  | n+1 => rise f φ z n + (φ (run f z (n+1)) - φ (run f z n))

def fall (f : X → X) (φ : X → Nat) (z : X) : Nat → Nat
  | 0 => 0
  | n+1 => fall f φ z n + (φ (run f z n) - φ (run f z (n+1)))

theorem balance (f : X → X) (φ : X → Nat) (z : X) (n : Nat) :
    φ z + rise f φ z n = φ (run f z n) + fall f φ z n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rise,fall]; omega

theorem closed_balance {f : X → X} (φ : X → Nat) {z : X} {n : Nat}
    (closed : run f z n = z) : rise f φ z n = fall f φ z n := by
  have eq := balance f φ z n
  rw [closed] at eq
  exact Nat.add_left_cancel eq

theorem no_rise {f : X → X} {φ : X → Nat} {z : X} {n : Nat}
    (down : ∀ k, k < n → φ (f (run f z k)) ≤ φ (run f z k)) :
    rise f φ z n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rise, run, ih (fun k hk => down k (by omega)),
      Nat.sub_eq_zero_of_le (down n (by omega))]

theorem loss_bound (f : X → X) (φ : X → Nat) (z : X) {k n : Nat} (lt : k < n) :
    φ (run f z k) - φ (f (run f z k)) ≤ fall f φ z n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fall,run]
    by_cases last : k = n
    · subst k; omega
    · have := ih (by omega)
      omega

/-- 闭轨上若没有任何上升，连一步严格下降都不可能。 -/
theorem closed_level {f : X → X} {φ : X → Nat} {z : X} {n : Nat}
    (closed : run f z n = z)
    (down : ∀ k, k < n → φ (f (run f z k)) ≤ φ (run f z k))
    (k : Nat) (lt : k < n) : φ (f (run f z k)) = φ (run f z k) := by
  have pay := closed_balance φ closed
  have zero := no_rise down
  have bound := loss_bound f φ z lt
  have step := down k lt
  omega

/-! ## 两种局部判据。每次只需要在已被用满的边界上提供动作。 -/

variable {V : Type} {G : Graph V} {v : V} {x : Shadow.Seat → V} {l : List V}

def Full (G : Graph V) (v : V) (c : V → Color) : Prop :=
  ∀ k : Color, ∃ y, G.edge v y ∧ c y = k

theorem full_of_no_double (w : Wheel G v x) (bad : ¬ DoubleUse G v)
    (z : State G v l) : Full G v z.val := by
  intro k
  apply Classical.byContradiction
  intro no
  have hole : ∀ y, G.edge v y → z.val y ≠ k := fun y e h => no ⟨y,e,h⟩
  exact bad ((double_iff w.rim rfl).mpr (restore z.property.1 hole))

/-- 若沿起始轨道保持局部条件 P，平时非增，在指定重复位置严格下降，
    那么可以补中心。假设只谈状态和动作，不引用不可着色性。 -/
theorem tick_descent (w : Wheel G v x) (hs : Supports (cut G v) l)
    (z : State G v l) (P : State G v l → Prop) (start : P z)
    (φ : State G v l → Nat) (special : Shadow.Seat)
    (ordinary : ∀ y, P y → Full G v y.val →
      P (tick w hs y) ∧ φ (tick w hs y) ≤ φ y)
    (strict : ∀ y, P y → Full G v y.val → root w y = special → φ (tick w hs y) < φ y) :
    DoubleUse G v := by
  apply Classical.byContradiction
  intro bad
  let f := tick w hs
  have full := full_of_no_double (l := l) w bad
  have reach (k : Nat) : P (run f z k) := by
    induction k with
    | zero => exact start
    | succ k ih => exact (ordinary _ ih (full _)).1
  obtain ⟨t,pos,ret⟩ := Return.full_return w hs bad z
  have down : ∀ k, k < 20*t → φ (f (run f z k)) ≤ φ (run f z k) :=
    fun k _ => (ordinary _ (reach k) (full _)).2
  let m := 5 - index (root w z) + index special
  have first := Fixed.index_lt (root w z)
  have target := Fixed.index_lt special
  have lt : m < 20*t := by unfold m; omega
  have atTarget : root w (run f z m) = special := by
    rw [(Return.read_run w hs bad z m).1]
    apply Return.index_inj
    rw [Return.position_phase]
    unfold m
    omega
  exact (Nat.ne_of_lt (strict _ (reach m) (full _) atTarget)) (closed_level ret down m lt)

/-- 不强制使用同一可逆换位。一次手术可严格减小主势，也可保持主势而
    消耗一份辅助预算。主势严格下降时，辅助预算允许重新增大。 -/
def Pays (φ ψ : X → Nat) (y z : X) : Prop :=
  φ z ≤ φ y ∧ (φ z = φ y → ψ z < ψ y)

theorem no_perpetual {P : X → Prop} {φ ψ : X → Nat}
    (step : ∀ y, P y → ∃ z, P z ∧ Pays φ ψ y z) (seed : X) (h : P seed) : False := by
  suffices stop : ∀ m n, ∀ y, P y → φ y = m → ψ y = n → False from
    stop _ _ seed h rfl rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m main =>
    intro n
    induction n using Nat.strongRecOn with
    | ind n aux =>
      intro y hy hm hn
      obtain ⟨z,hz,le,quiet⟩ := step y hy
      by_cases eq : φ z = φ y
      · have := quiet eq
        exact aux (ψ z) (by omega) z hz (eq.trans hm) rfl
      · exact main (φ z) (by omega) (ψ z) z hz rfl rfl

/-- 每个当前满色状态只要求至少一条合格出口；关系 R 可指定允许改动哪些点。
    不需要其余可选动作满足下降关系。 -/
theorem surgery_descent (w : Wheel G v x) (seed : State G v l)
    (P : State G v l → Prop) (start : P seed)
    (R : State G v l → State G v l → Prop) (φ ψ : State G v l → Nat)
    (step : ∀ y, P y → Full G v y.val →
      ∃ z, R y z ∧ P z ∧ Pays φ ψ y z) : DoubleUse G v := by
  apply Classical.byContradiction
  intro bad
  apply no_perpetual (P := P) (φ := φ) (ψ := ψ) _ seed start
  intro y hy
  obtain ⟨z,_,hz,paid⟩ := step y hy (full_of_no_double w bad y)
  exact ⟨z,hz,paid⟩

/-! ## 两处真实缩边，按相反次序补回

先借中心 v 合并 a、b。记所得图为 H。再借 H 中的 u 合并 y、z，
用所得更小子式的任意着色开始回填。H 中 u 至多四邻，且 y、z
已经同色；补 u 不动 y、z。回到原图时，两对合并便同时保留。
-/

variable {H : Graph V} {a b u y z : V}

/-- 小图着色按指定映射拉回，保留映射之外的所有约束。 -/
theorem pull_explicit (gap : ¬ G.edge a b) {c : V → Color}
    (hc : Proper (fuse G v a b).edge c) :
    Proper (cut G v).edge (c ∘ rename b a) := by
  intro i j e eq
  apply hc (rename b a i) (rename b a j) _ eq
  refine ⟨?_,i,j,e,rfl,rfl⟩
  by_cases ib : i = b
  · subst i
    have jb : j ≠ b := by rintro rfl; exact G.irr _ e.1
    rw [rename_at,rename_off jb]
    intro aj
    exact gap (aj.symm ▸ G.symm e.1)
  rw [rename_off ib]
  by_cases jb : j = b
  · subst j
    rw [rename_at]
    intro ia
    exact gap (ia ▸ e.1)
  rw [rename_off jb]
  rintro rfl
  exact G.irr _ e.1

theorem refill (rim : Rim H u l) (short : l.length ≤ 4)
    (uy : H.edge u y) (uz : H.edge u z) (yz : y ≠ z)
    {c : V → Color} (hc : Proper (cut H u).edge c) (same : c y = c z) :
    ∃ d, Proper H.edge d ∧ d y = d z := by
  classical
  have spare : ∃ k, ∀ i, H.edge u i → c i ≠ k := by
    apply Classical.byContradiction
    intro no
    have all : palette ⊆ l.map c := by
      intro k _
      apply Classical.byContradiction
      intro absent
      exact no ⟨k,fun i ei eq => absent (List.mem_map.mpr ⟨i,(rim.2 i).mpr ei,eq⟩)⟩
    have := fifth_slot all ((rim.2 y).mpr uy) ((rim.2 z).mpr uz) yz same
    omega
  obtain ⟨k,hole⟩ := spare
  let d := fun i => if i = u then k else c i
  have off (i) (ui : H.edge u i) : d i = c i := by
    have ne : i ≠ u := by rintro rfl; exact H.irr _ ui
    exact ite_eq_right ne
  have here : d u = k := ite_eq_left rfl
  refine ⟨d,?_,(off _ uy).trans (same.trans (off _ uz).symm)⟩
  intro i j e
  by_cases iu : i = u
  · subst i; rw [here,off _ e]; exact Ne.symm (hole _ e)
  by_cases ju : j = u
  · subst j; rw [here,off _ (H.symm e)]; exact hole _ (H.symm e)
  simpa only [d,ite_eq_right iu,ite_eq_right ju] using hc _ _ ⟨e,iu,ju⟩

/-- 条件只检查图边、点名和一次合并后的一个度数。第二处允许直接
    在缩并图上找，不要求它在原图中度数已小于五。 -/
structure TwoSites (G : Graph V) (v a b u y z : V) : Prop where
  va : G.edge v a
  vb : G.edge v b
  vy : G.edge v y
  vz : G.edge v z
  ab : a ≠ b
  yz : y ≠ z
  ya : y ≠ a
  za : z ≠ a
  yb : y ≠ b
  zb : z ≠ b
  gap : ¬ G.edge a b
  uy : (fuse G v a b).edge u y
  uz : (fuse G v a b).edge u z
  next_gap : ¬ (fuse G v a b).edge y z
  small : ∃ t, Rim (fuse G v a b) u t ∧ t.length ≤ 4

theorem TwoSites.minor (h : TwoSites G v a b u y z) :
    Minor G (fuse (fuse G v a b) u y z) :=
  .trans (fuseMinor h.va h.vb h.ab) (fuseMinor h.uy h.uz h.yz)

/-- 较小子式的着色可以同时兑现两对复用，而无须混合两份独立的着色。 -/
theorem TwoSites.lift (h : TwoSites G v a b u y z)
    (small : Colorable (fuse (fuse G v a b) u y z).edge) : DoubleUse G v := by
  obtain ⟨c,hc,same⟩ := pull_fuse h.next_gap small
  obtain ⟨l,rim,short⟩ := h.small
  obtain ⟨d,hd,eq⟩ := refill rim short h.uy h.uz h.yz hc same
  refine ⟨d ∘ rename b a,a,b,y,z,pull_explicit h.gap hd,
    h.va,h.vb,h.vy,h.vz,h.ab,h.yz,h.ya,h.za,?_,?_⟩
  · simp only [Function.comp_apply,rename_off h.ab,rename_at]
  · simpa only [Function.comp_apply,rename_off h.yb,rename_off h.zb] using eq

theorem TwoSites.smaller (h : TwoSites G v a b u y z) (hs : Supports G l) :
    ∃ t, Supports (fuse (fuse G v a b) u y z) t ∧ t.length < l.length := by
  classical
  have hv := (hs.2 _ _ h.va).1
  have av : a ≠ v := fun e => G.irr v (e ▸ h.va)
  have ha : a ∈ l.erase v :=
    (List.mem_erase_of_ne av).mpr (hs.2 _ _ h.va).2
  have first : Supports (fuse G v a b) (l.erase v) := image_support (cut_support hs) ha
  have hy := (first.2 _ _ h.uy).2
  have sub : Supports (cut (fuse G v a b) u) (l.erase v) :=
    ⟨first.1,fun i j e => first.2 i j e.1⟩
  refine ⟨l.erase v,image_support sub hy,?_⟩
  rw [List.length_erase_of_mem hv]
  have := List.length_pos_of_mem hv
  omega

theorem two_site_step (w : Wheel G v x) (h : TwoSites G v a b u y z) (hs : Supports G l)
    (ih : ∀ H t, Minor G H → Supports H t → t.length < l.length → Colorable H.edge) :
    Colorable G.edge := by
  obtain ⟨t,ht,lt⟩ := h.smaller hs
  exact (double_iff w.rim rfl).mp (h.lift (ih _ t h.minor ht lt))

/-- 任何临界五邻点都排斥这种双手术。这里只用五邻点表，不要求已给环序。 -/
theorem critical_excludes (critical : Critical G l) {t : List V}
    (rim : Rim G v t) (short : t.length ≤ 5) : ¬ TwoSites G v a b u y z := by
  intro h
  obtain ⟨s,hs,lt⟩ := h.smaller critical.supp
  exact critical.no_double rim short (h.lift (critical.smaller _ s h.minor hs lt))

/-- 合并后的点名不同于目标 a 时，它在原图中的来源唯一。 -/
theorem from_unchanged {i j : V} (ja : j ≠ a) (h : rename b a i = j) : i = j := by
  by_cases e : i = b
  · rw [e,rename_at] at h
    exact False.elim (ja h.symm)
  · exact (rename_off e).symm.trans h

/-- 原图上的一个充分条件。v、u 共有四个不同邻点，能把它们
    分成两对不相邻点，且 u 的度至多五。第一次合并已经使 u 的度至少减一。 -/
theorem shared_neighbors {t : List V} (rim : Rim G u t) (short : t.length ≤ 5)
    (uv : u ≠ v) (va : G.edge v a) (vb : G.edge v b) (vy : G.edge v y) (vz : G.edge v z)
    (ua : G.edge u a) (ub : G.edge u b) (uy : G.edge u y) (uz : G.edge u z)
    (ab : a ≠ b) (yz : y ≠ z) (ya : y ≠ a) (za : z ≠ a) (yb : y ≠ b) (zb : z ≠ b)
    (gap : ¬ G.edge a b) (gap' : ¬ G.edge y z) : TwoSites G v a b u y z := by
  classical
  have ua' : u ≠ a := fun e => G.irr u (e.symm ▸ ua)
  have ub' : u ≠ b := fun e => G.irr u (e.symm ▸ ub)
  have survives (j : V) (uj : G.edge u j) (vj : G.edge v j) (jb : j ≠ b) :
      (fuse G v a b).edge u j :=
    ⟨fun h => G.irr j (h ▸ uj),u,j,⟨uj,uv,fun h => G.irr v (h ▸ vj)⟩,
      rename_off ub',rename_off jb⟩
  refine ⟨va,vb,vy,vz,ab,yz,ya,za,yb,zb,gap,survives _ uy vy yb,survives _ uz vz zb,?_,?_⟩
  · rintro ⟨_,i,j,e,hi,hj⟩
    have iy := from_unchanged ya hi
    have jz := from_unchanged za hj
    exact gap' (iy ▸ jz ▸ e.1)
  · let H := fuse G v a b
    have cover (j) (e : H.edge u j) : j ∈ t.erase b := by
      obtain ⟨_,k,r,edge,hk,hr⟩ := e
      have ku := from_unchanged ua' hk
      have base : G.edge u r := ku ▸ edge.1
      by_cases rb : r = b
      · rw [rb,rename_at] at hr
        exact hr ▸ (List.mem_erase_of_ne ab).mpr ((rim.2 a).mpr ua)
      · rw [rename_off rb] at hr
        exact hr ▸ (List.mem_erase_of_ne rb).mpr ((rim.2 r).mpr base)
    refine ⟨Euler.neighbors H.edge (t.erase b) u,
      ⟨Euler.neighbors_nodup (rim.1.erase _) _,fun j =>
        Euler.mem_neighbors.trans ⟨And.right,fun e => ⟨cover j e,e⟩⟩⟩,?_⟩
    apply Nat.le_trans (Euler.neighbors_length _)
    rw [List.length_erase_of_mem ((rim.2 b).mpr ub)]
    omega

end Xinghan.Surgery
