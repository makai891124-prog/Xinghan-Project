import SharedLimit

/-!
# 六步对边闭走的异侧情形

若 0 和 7 落在两侧，先排除同侧重复的时刻集。两个首尾窗口把
同侧记录的差异集中到时刻 3、4。若总和非零，有一个 7 侧点同时含 3，
它的两个邻点固定整圈的方向和时刻集，环和的绝对值为十。
-/

namespace Xinghan.Ten

open Classical

variable {U V W X Y Z : Stamp}

structure Across (U V : Stamp) : Prop where
  left : Sparse U
  right : Sparse V
  lu : Avoid U
  rv : Avoid V
  pair : Pair U V
  zero : U 0
  seven : V 7
  gate : Gate U V

structure AcrossSix (U V W X Y Z : Stamp) : Prop where
  uv : Across U V
  wv : Across W V
  wx : Across W X
  yx : Across Y X
  yz : Across Y Z
  uz : Across U Z

noncomputable def circuitSix (U V W X Y Z : Stamp) :=
  winding U V + winding V W + winding W X + winding X Y + winding Y Z + winding Z U

theorem AcrossSix.rotate (c : AcrossSix U V W X Y Z) : AcrossSix W X Y Z U V :=
  ⟨c.wx,c.yx,c.yz,c.uz,c.uv,c.wv⟩

theorem AcrossSix.mirror (c : AcrossSix U V W X Y Z) : AcrossSix W V U Z Y X :=
  ⟨c.wv,c.uv,c.uz,c.yz,c.yx,c.wx⟩

theorem rotate_six (U V W X Y Z : Stamp) : circuitSix W X Y Z U V = circuitSix U V W X Y Z := by
  unfold circuitSix; omega

theorem reverse_six (U V W X Y Z : Stamp) : circuitSix W V U Z Y X = -circuitSix U V W X Y Z := by
  unfold circuitSix
  rw [winding_reverse W V,winding_reverse V U,winding_reverse U Z,winding_reverse Z Y,
    winding_reverse Y X,winding_reverse X W]
  omega

theorem Across.off7 (a : Across U V) : ¬ U 7 := fun h => a.pair.1 7 h a.seven
theorem Across.off0 (a : Across U V) : ¬ V 0 := a.pair.1 0 a.zero

theorem AcrossSix.distinct (c : AcrossSix U V W X Y Z)
    (nz : circuitSix U V W X Y Z ≠ 0) : U ≠ W ∧ V ≠ X := by
  rcases c with ⟨a,b,d,e,g,h⟩
  unfold circuitSix at nz
  constructor
  · rintro rfl
    have q := opposite_zero d.left d.right e.left g.right d.pair (reverse_pair e.pair) g.pair
      (reverse_pair h.pair) d.lu d.rv e.lu g.rv d.zero d.off7 d.gate e.gate g.gate h.gate
    rw [winding_reverse V U] at nz
    omega
  · rintro rfl
    have q := opposite_zero a.left a.right e.left g.right a.pair (reverse_pair e.pair) g.pair
      (reverse_pair h.pair) a.lu a.rv e.lu g.rv a.zero a.off7 a.gate e.gate g.gate h.gate
    rw [winding_reverse V W] at nz
    omega

theorem AcrossSix.ends (c : AcrossSix U V W X Y Z)
    (nz : circuitSix U V W X Y Z ≠ 0) : ¬ V 2 ∧ ¬ W 5 := by
  obtain ⟨nw,nx⟩ := c.distinct nz
  rcases c with ⟨a,b,d,_⟩
  exact ⟨Gate.no_two a.left a.right b.left a.pair b.pair a.lu b.lu a.zero b.zero a.off7 b.off7
      a.seven a.gate b.gate nw,
    Gate.no_five b.left b.right d.right b.pair d.pair b.rv d.rv b.off0 d.off0 b.seven d.seven
      b.zero b.gate d.gate nx⟩

theorem AcrossSix.has_three (c : AcrossSix U V W X Y Z)
    (nz : circuitSix U V W X Y Z ≠ 0) : V 3 ∨ X 3 ∨ Z 3 := by
  apply byContradiction
  intro off
  obtain ⟨v3,off⟩ := not_or.mp off
  obtain ⟨x3,z3⟩ := not_or.mp off
  have n₁ : circuitSix W X Y Z U V ≠ 0 := by rwa [rotate_six]
  have n₂ : circuitSix Y Z U V W X ≠ 0 := by rw [rotate_six]; exact n₁
  have u := c.distinct nz
  have w := c.rotate.distinct n₁
  have y := c.rotate.rotate.distinct n₂
  have v2 := (c.ends nz).1
  have x2 := (c.rotate.ends n₁).1
  have z2 := (c.rotate.rotate.ends n₂).1
  have force {A B C : Stamp} (ab : Across A B) (ac : Across A C)
      (b2 : ¬ B 2) (c2 : ¬ C 2) (b3 : ¬ B 3) (c3 : ¬ C 3) (ne : B ≠ C) :=
    force_three ab.left ab.right ac.right ab.pair ac.pair ab.rv ac.rv ab.off0 ac.off0
      ab.seven ac.seven ab.zero b2 c2 b3 c3 ne
  have u3 := force c.uz c.uv z2 v2 z3 v3 y.2
  have w3 := force c.wv c.wx v2 x2 v3 x3 u.2
  have y3 := force c.yx c.yz x2 z2 x3 z3 w.2
  have next {A B C : Stamp} (ab : Across A B) (cb : Across C B)
      (a3 : A 3) (c3 : C 3) (ne : A ≠ C) :=
    force_four ab.left ab.right cb.left ab.pair cb.pair ab.lu cb.lu ab.zero cb.zero
      ab.off7 cb.off7 ab.seven a3 c3 ne
  have v4 := next c.uv c.wv u3 w3 u.1
  have x4 := next c.wx c.yx w3 y3 w.1
  have z4 := next c.yz c.uz y3 u3 y.1
  have zh {A B : Stamp} (ab : Across A B) (a3 : A 3) :=
    zero_height ab.left ab.lu ab.zero ab.off7 a3
  have sh {A B : Stamp} (ab : Across A B) (b4 : B 4) :=
    seven_height ab.right ab.rv ab.off0 ab.seven b4
  have a := zh c.uv u3
  have b := sh c.uv v4
  have d := zh c.wx w3
  have e := sh c.wx x4
  have g := zh c.yz y3
  have h := sh c.yz z4
  apply nz
  unfold circuitSix
  rw [near_center a b,near_center b d,near_center d e,near_center e g,near_center g h,near_center h a]
  omega


/-- 037 和 047 之外，异侧六步障碍唯一的顺序，允许重新定向。 -/
def AcrossForm (U V W X Y Z : Stamp) : Prop :=
  (∀ t, U t ↔ t = 0 ∨ t = 4) ∧ (∀ t, V t ↔ t = 3 ∨ t = 7) ∧
  (∀ t, W t ↔ t = 0 ∨ t = 6) ∧ (∀ t, X t ↔ t = 1 ∨ t = 4 ∨ t = 7) ∧
  (∀ t, Y t ↔ t = 0 ∨ t = 3 ∨ t = 6) ∧ (∀ t, Z t ↔ t = 1 ∨ t = 7)

theorem AcrossSix.choose_four (c : AcrossSix U V W X Y Z)
    (nz : circuitSix U V W X Y Z ≠ 0) (v3 : V 3) : U 4 ∨ W 4 := by
  have n : circuitSix Y Z U V W X ≠ 0 := by rw [rotate_six,rotate_six]; exact nz
  have u5 := (c.rotate.rotate.ends n).2
  have w5 := (c.ends nz).2
  have u3 : ¬ U 3 := fun m => c.uv.pair.1 3 m v3
  have w3 : ¬ W 3 := fun m => c.wv.pair.1 3 m v3
  apply byContradiction
  intro off
  obtain ⟨u4,w4⟩ := not_or.mp off
  have v4 : ¬ V 4 := (c.uv.right 3 v3).1
  have u6 := last_window c.uv.right c.uv.pair c.uv.seven v4 u4 u5
  have w6 := last_window c.wv.right c.wv.pair c.wv.seven v4 w4 w5
  exact (c.distinct nz).1 (zero_equal c.uv.left c.wv.left c.uv.lu c.wv.lu c.uv.zero c.wv.zero
    c.uv.off7 c.wv.off7 (iff_of_false u3 w3) (iff_of_false u4 w4) (iff_of_false u5 w5)
    (iff_of_true u6 w6))

theorem Across.only_three (a : Across U V) (v3 : V 3) : ∀ t, V t ↔ t = 3 ∨ t = 7 := by
  have v1 : ¬ V 1 := fun m => (a.right 1 m).2 v3
  have v2 : ¬ V 2 := fun m => (a.right 2 m).1 v3
  have v4 : ¬ V 4 := (a.right 3 v3).1
  intro t
  simpa [v1,v2,v3,v4,or_comm] using seven_shape a.right a.rv a.off0 a.seven t

theorem AcrossSix.canonical (c : AcrossSix U V W X Y Z)
    (nz : circuitSix U V W X Y Z ≠ 0) (v3 : V 3) (u4 : U 4) :
    AcrossForm U V W X Y Z := by
  have n₁ : circuitSix W X Y Z U V ≠ 0 := by rwa [rotate_six]
  have n₂ : circuitSix Y Z U V W X ≠ 0 := by rw [rotate_six]; exact n₁
  have ne := c.distinct nz
  have nx := c.rotate.distinct n₁
  have ny := c.rotate.rotate.distinct n₂
  have x2 := (c.rotate.ends n₁).1
  have z2 := (c.rotate.rotate.ends n₂).1
  have w5 := (c.ends nz).2
  have u3 : ¬ U 3 := fun m => c.uv.pair.1 3 m v3
  have w3 : ¬ W 3 := fun m => c.wv.pair.1 3 m v3
  have u5 : ¬ U 5 := (c.uv.left 4 u4).1
  have u6 : ¬ U 6 := (c.uv.left 4 u4).2
  have w4 : ¬ W 4 := by
    intro m
    exact ne.1 (zero_equal c.uv.left c.wv.left c.uv.lu c.wv.lu c.uv.zero c.wv.zero
      c.uv.off7 c.wv.off7 (iff_of_false u3 w3) (iff_of_true u4 m) (iff_of_false u5 w5)
      (iff_of_false u6 (c.wv.left 4 m).2))
  have w6 := last_window c.wv.right c.wv.pair c.wv.seven (c.uv.right 3 v3).1 w4 w5
  have x3 : ¬ X 3 := fun m => ne.2 (funext fun t =>
    propext ((c.uv.only_three v3 t).trans (c.wx.only_three m t).symm))
  have z3 : ¬ Z 3 := fun m => ny.2 (funext fun t =>
    propext ((c.uz.only_three m t).trans (c.uv.only_three v3 t).symm))
  have x1 := first_window c.wx.left c.wx.pair c.wx.zero w3 x2 x3
  have z1 := first_window c.uz.left c.uz.pair c.uz.zero u3 z2 z3
  have x4 := (middle_window c.wx.pair (c.wx.left 0 c.wx.zero).2 w3 x2 x3).resolve_left w4
  have z4 := c.uz.pair.1 4 u4
  have y3 := force_three c.yx.left c.yx.right c.yz.right c.yx.pair c.yz.pair c.yx.rv c.yz.rv
    c.yx.off0 c.yz.off0 c.yx.seven c.yz.seven c.yx.zero x2 z2 x3 z3 nx.2
  have y4 : ¬ Y 4 := (c.yx.left 3 y3).1
  have y5 : ¬ Y 5 := (c.yx.left 3 y3).2
  have y6 := last_window c.yz.right c.yz.pair c.yz.seven z4 y4 y5
  refine ⟨?_,c.uv.only_three v3,?_,?_,?_,?_⟩
  · intro t
    simpa [u3,u4,u5,u6] using zero_shape c.uv.left c.uv.lu c.uv.zero c.uv.off7 t
  · intro t
    simpa [w3,w4,w5,w6] using zero_shape c.wx.left c.wx.lu c.wx.zero c.wx.off7 t
  · intro t
    simpa [x1,x2,x3,x4,or_left_comm,or_comm,or_assoc] using
      seven_shape c.wx.right c.wx.rv c.wx.off0 c.wx.seven t
  · intro t
    simpa [y3,y4,y5,y6] using zero_shape c.yz.left c.yz.lu c.yz.zero c.yz.off7 t
  · intro t
    simpa [z1,z2,z3,z4,or_comm] using seven_shape c.yz.right c.yz.rv c.yz.off0 c.yz.seven t


theorem twin_long {A : Stamp} {j k : Time} (ne : j ≠ k) (diff : j + 4 = k ∨ k + 4 = j)
    (shape : ∀ t, A t ↔ t = j ∨ t = k) : Long A := by
  constructor
  · rw [size,mass_two _ ne shape]
    decide
  rcases diff with h|h
  · exact ⟨j,(shape _).mpr (.inl rfl),(shape _).mpr (.inr h)⟩
  · exact ⟨k,(shape _).mpr (.inr rfl),(shape _).mpr (.inl h)⟩

theorem AcrossForm.value (pattern : AcrossForm U V W X Y Z) :
    circuitSix U V W X Y Z = 10 := by
  obtain ⟨a,b,d,e,g,h⟩ := pattern
  have la := twin_long (j := 0) (k := 4) (by decide) (by decide) a
  have lb := twin_long (j := 3) (k := 7) (by decide) (by decide) b
  have ld := twin_long (j := 0) (k := 6) (by decide) (by decide) d
  have lh := twin_long (j := 1) (k := 7) (by decide) (by decide) h
  have me := fun f => mass_three f (a := 1) (b := 4) (d := 7) (by decide) (by decide) (by decide) e
  have mg := fun f => mass_three f (a := 0) (b := 3) (d := 6) (by decide) (by decide) (by decide) g
  have le : ¬ Long X := by
    intro l
    have t := l.1
    rw [size,me] at t
    contradiction
  have lg : ¬ Long Y := by
    intro l
    have t := l.1
    rw [size,mg] at t
    contradiction
  have xe : height X = -1 := by rw [height,size,me,me]; decide
  have yg : height Y = -2 := by rw [height,size,mg,mg]; decide
  unfold circuitSix winding TenLocal.weight
  simp only [la,lb,ld,lh,le,lg,height_two (a := 0) (b := 4) (by decide) a,
    height_two (a := 3) (b := 7) (by decide) b,height_two (a := 0) (b := 6) (by decide) d,
    height_two (a := 1) (b := 7) (by decide) h,xe,yg]
  decide

def AcrossChoice (U V W X Y Z : Stamp) :=
  AcrossForm U V W X Y Z ∨ AcrossForm W V U Z Y X

theorem AcrossSix.choice (c : AcrossSix U V W X Y Z)
    (nz : circuitSix U V W X Y Z ≠ 0) (v3 : V 3) : AcrossChoice U V W X Y Z := by
  rcases c.choose_four nz v3 with u4 | w4
  · exact .inl (c.canonical nz v3 u4)
  · exact .inr (c.mirror.canonical (by rw [reverse_six]; omega) v3 w4)

theorem AcrossSix.reduced (c : AcrossSix U V W X Y Z)
    (nz : circuitSix U V W X Y Z ≠ 0) :
    AcrossChoice U V W X Y Z ∨ AcrossChoice W X Y Z U V ∨ AcrossChoice Y Z U V W X := by
  have n₁ : circuitSix W X Y Z U V ≠ 0 := by rwa [rotate_six]
  have n₂ : circuitSix Y Z U V W X ≠ 0 := by rw [rotate_six]; exact n₁
  exact (c.has_three nz).imp (c.choice nz) (Or.imp (c.rotate.choice n₁) (c.rotate.rotate.choice n₂))

theorem AcrossChoice.ten (choice : AcrossChoice U V W X Y Z) :
    circuitSix U V W X Y Z = 10 ∨ circuitSix U V W X Y Z = -10 := by
  rcases choice with h|h
  · exact .inl h.value
  · have val := h.value
    rw [reverse_six] at val
    omega

theorem AcrossSix.ten (c : AcrossSix U V W X Y Z) (nz : circuitSix U V W X Y Z ≠ 0) :
    circuitSix U V W X Y Z = 10 ∨ circuitSix U V W X Y Z = -10 := by
  rcases c.reduced nz with x|x|x
  · exact x.ten
  · have t := x.ten
    rwa [rotate_six] at t
  · have t := x.ten
    rwa [rotate_six,rotate_six] at t

end Xinghan.Ten
