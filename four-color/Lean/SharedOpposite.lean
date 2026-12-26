import CoherentFour

/-!
# 四条 AD 对边同时受两项时刻约束时的精确抵消

含 0 的端点不含 7，另一端必含 7 而不含 0。
两条对角线的时刻集若都不重复，由覆盖与 Gate 迫使
前一侧包含 0、3，后一侧包含 4、7，且各自只剩一个可选时刻。
四个中心都落在同一个长度为一的区间，不触发长对修正。
-/

namespace Xinghan.Ten

open Classical
variable {U V W X : Stamp}

def Gate (U V : Stamp) := (V 2 → U 3) ∧ (U 5 → V 4)

theorem first_window (hu : Sparse U) (uv : Pair U V)
    (z : U 0) (u3 : ¬ U 3) (v2 : ¬ V 2) (v3 : ¬ V 3) : V 1 := by
  have h : (U 1 ∨ U 2 ∨ U 3) ∨ V 1 ∨ V 2 ∨ V 3 := uv.2 1
  have u1 : ¬ U 1 := (hu 0 z).1
  have u2 : ¬ U 2 := (hu 0 z).2
  exact (h.resolve_left (not_or.mpr ⟨u1,not_or.mpr ⟨u2,u3⟩⟩)).resolve_right (not_or.mpr ⟨v2,v3⟩)

theorem last_window (hv : Sparse V) (uv : Pair U V)
    (s : V 7) (v4 : ¬ V 4) (u4 : ¬ U 4) (u5 : ¬ U 5) : U 6 := by
  have h : (U 4 ∨ U 5 ∨ U 6) ∨ V 4 ∨ V 5 ∨ V 6 := uv.2 4
  have v5 : ¬ V 5 := fun k => (hv 5 k).2 s
  have v6 : ¬ V 6 := fun k => (hv 6 k).1 s
  exact ((h.resolve_right (not_or.mpr ⟨v4,not_or.mpr ⟨v5,v6⟩⟩)).resolve_left u4).resolve_left u5

theorem Gate.at_two (g : Gate U V) (hu : Sparse U) (hv : Sparse V)
    (uv : Pair U V) (s : V 7) (v2 : V 2) : U 3 ∧ U 6 := by
  have a := g.1 v2
  exact ⟨a,last_window hv uv s (hv 2 v2).2 (hu 3 a).1 (hu 3 a).2⟩

theorem Gate.at_five (g : Gate U V) (hu : Sparse U) (hv : Sparse V)
    (uv : Pair U V) (z : U 0) (u5 : U 5) : V 1 ∧ V 4 := by
  have a := g.2 u5
  exact ⟨first_window hu uv z (fun e => (hu 3 e).2 u5) (fun e => (hv 2 e).2 a)
    (fun e => (hv 3 e).1 a),a⟩


theorem zero_shape (hu : Sparse U) (au : Avoid U) (z : U 0) (s : ¬ U 7) (i : Time) :
    U i ↔ i = 0 ∨ (i = 3 ∧ U 3) ∨ (i = 4 ∧ U 4) ∨ (i = 5 ∧ U 5) ∨ (i = 6 ∧ U 6) := by
  constructor
  · intro m
    have avoid (j) (off : ¬ U j) : i.val ≠ j.val := fun h => off (Fin.ext h ▸ m)
    have h1 := avoid 1 (hu 0 z).1
    have h2 := avoid 2 (hu 0 z).2
    have h7 := avoid 7 s
    have h8 := avoid 8 au.1
    have h9 := avoid 9 au.2
    have e : i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by simp only [Fin.ext_iff]; omega
    rcases e with rfl|rfl|rfl|rfl|rfl <;> simp [m]
  · rintro (rfl|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩) <;> assumption

theorem seven_shape (hv : Sparse V) (av : Avoid V) (z : ¬ V 0) (s : V 7) (i : Time) :
    V i ↔ i = 7 ∨ (i = 1 ∧ V 1) ∨ (i = 2 ∧ V 2) ∨ (i = 3 ∧ V 3) ∨ (i = 4 ∧ V 4) := by
  constructor
  · intro m
    have avoid (j) (off : ¬ V j) : i.val ≠ j.val := fun h => off (Fin.ext h ▸ m)
    have h0 := avoid 0 z
    have h5 := avoid 5 (fun k => (hv 5 k).2 s)
    have h6 := avoid 6 (fun k => (hv 6 k).1 s)
    have h8 := avoid 8 av.1
    have h9 := avoid 9 av.2
    have e : i = 7 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp only [Fin.ext_iff]; omega
    rcases e with rfl|rfl|rfl|rfl|rfl <;> simp [m]
  · rintro (rfl|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩) <;> assumption

theorem zero_equal (hu : Sparse U) (hw : Sparse W) (au : Avoid U) (aw : Avoid W)
    (u0 : U 0) (w0 : W 0) (u7 : ¬ U 7) (w7 : ¬ W 7)
    (a : U 3 ↔ W 3) (b : U 4 ↔ W 4) (c : U 5 ↔ W 5) (d : U 6 ↔ W 6) : U = W := by
  funext i
  apply propext
  rw [zero_shape hu au u0 u7,zero_shape hw aw w0 w7,a,b,c,d]

theorem seven_equal (hv : Sparse V) (hx : Sparse X) (av : Avoid V) (ax : Avoid X)
    (v0 : ¬ V 0) (x0 : ¬ X 0) (v7 : V 7) (x7 : X 7)
    (a : V 1 ↔ X 1) (b : V 2 ↔ X 2) (c : V 3 ↔ X 3) (d : V 4 ↔ X 4) : V = X := by
  funext i
  apply propext
  rw [seven_shape hv av v0 v7,seven_shape hx ax x0 x7,a,b,c,d]


theorem Gate.no_two (hu : Sparse U) (hv : Sparse V) (hw : Sparse W)
    (uv : Pair U V) (wv : Pair W V) (au : Avoid U) (aw : Avoid W)
    (u0 : U 0) (w0 : W 0) (u7 : ¬ U 7) (w7 : ¬ W 7) (v7 : V 7)
    (g : Gate U V) (h : Gate W V) (ne : U ≠ W) : ¬ V 2 := by
  intro m
  obtain ⟨a,b⟩ := g.at_two hu hv uv v7 m
  obtain ⟨c,d⟩ := h.at_two hw hv wv v7 m
  exact ne (zero_equal hu hw au aw u0 w0 u7 w7 (iff_of_true a c)
    (iff_of_false (hu 3 a).1 (hw 3 c).1) (iff_of_false (hu 3 a).2 (hw 3 c).2) (iff_of_true b d))

theorem Gate.no_five (hu : Sparse U) (hv : Sparse V) (hx : Sparse X)
    (uv : Pair U V) (ux : Pair U X) (av : Avoid V) (ax : Avoid X)
    (v0 : ¬ V 0) (x0 : ¬ X 0) (v7 : V 7) (x7 : X 7) (u0 : U 0)
    (g : Gate U V) (l : Gate U X) (ne : V ≠ X) : ¬ U 5 := by
  intro m
  obtain ⟨a,b⟩ := g.at_five hu hv uv u0 m
  obtain ⟨c,d⟩ := l.at_five hu hx ux u0 m
  exact ne (seven_equal hv hx av ax v0 x0 v7 x7 (iff_of_true a c)
    (iff_of_false (hv 1 a).1 (hx 1 c).1) (iff_of_false (hv 1 a).2 (hx 1 c).2) (iff_of_true b d))

theorem middle_window (uv : Pair U V)
    (u2 : ¬ U 2) (u3 : ¬ U 3) (v2 : ¬ V 2) (v3 : ¬ V 3) : U 4 ∨ V 4 := by
  have h : (U 2 ∨ U 3 ∨ U 4) ∨ V 2 ∨ V 3 ∨ V 4 := uv.2 2
  simpa [u2,u3,v2,v3] using h


theorem three_absent (hu : Sparse U) (hv : Sparse V) (hw : Sparse W) (hx : Sparse X)
    (uv : Pair U V) (wv : Pair W V) (wx : Pair W X) (ux : Pair U X)
    (au : Avoid U) (av : Avoid V) (aw : Avoid W) (ax : Avoid X)
    (u0 : U 0) (w0 : W 0) (u7 : ¬ U 7) (w7 : ¬ W 7)
    (v0 : ¬ V 0) (x0 : ¬ X 0) (v7 : V 7) (x7 : X 7)
    (u5 : ¬ U 5) (w5 : ¬ W 5) (x2 : ¬ X 2) (ne : U ≠ W) (ne' : V ≠ X) : ¬ V 3 := by
  intro v3
  have u3 : ¬ U 3 := fun p => uv.1 3 p v3
  have w3 : ¬ W 3 := fun p => wv.1 3 p v3
  have x3 : ¬ X 3 := by
    intro m
    apply ne'
    exact seven_equal hv hx av ax v0 x0 v7 x7
      (iff_of_false (fun p => (hv 1 p).2 v3) (fun p => (hx 1 p).2 m))
      (iff_of_false (fun p => (hv 2 p).1 v3) x2) (iff_of_true v3 m)
      (iff_of_false (hv 3 v3).1 (hx 3 m).1)
  apply ne
  refine zero_equal hu hw au aw u0 w0 u7 w7 (iff_of_false u3 w3) ?_ (iff_of_false u5 w5) ?_
  · exact ⟨fun a => (middle_window wx (hw 0 w0).2 w3 x2 x3).resolve_right (ux.1 4 a),
      fun a => (middle_window ux (hu 0 u0).2 u3 x2 x3).resolve_right (wx.1 4 a)⟩
  · by_cases m : X 4
    · exact iff_of_true (last_window hv uv v7 (hv 3 v3).1 (fun p => ux.1 4 p m) u5)
        (last_window hv wv v7 (hv 3 v3).1 (fun p => wx.1 4 p m) w5)
    · have u4 := (middle_window ux (hu 0 u0).2 u3 x2 x3).resolve_right m
      have w4 := (middle_window wx (hw 0 w0).2 w3 x2 x3).resolve_right m
      exact iff_of_false (hu 4 u4).2 (hw 4 w4).2

theorem force_three (hu : Sparse U) (hv : Sparse V) (hx : Sparse X)
    (uv : Pair U V) (ux : Pair U X) (av : Avoid V) (ax : Avoid X)
    (v0 : ¬ V 0) (x0 : ¬ X 0) (v7 : V 7) (x7 : X 7) (u0 : U 0)
    (v2 : ¬ V 2) (x2 : ¬ X 2) (v3 : ¬ V 3) (x3 : ¬ X 3) (ne : V ≠ X) : U 3 := by
  apply Classical.byContradiction
  intro u3
  apply ne
  refine seven_equal hv hx av ax v0 x0 v7 x7
    (iff_of_true (first_window hu uv u0 u3 v2 v3) (first_window hu ux u0 u3 x2 x3))
    (iff_of_false v2 x2) (iff_of_false v3 x3) ?_
  exact ⟨fun a => (middle_window ux (hu 0 u0).2 u3 x2 x3).resolve_left (fun p => uv.1 4 p a),
    fun a => (middle_window uv (hu 0 u0).2 u3 v2 v3).resolve_left (fun p => ux.1 4 p a)⟩

theorem force_four (hu : Sparse U) (hv : Sparse V) (hw : Sparse W)
    (uv : Pair U V) (wv : Pair W V) (au : Avoid U) (aw : Avoid W)
    (u0 : U 0) (w0 : W 0) (u7 : ¬ U 7) (w7 : ¬ W 7) (v7 : V 7)
    (u3 : U 3) (w3 : W 3) (ne : U ≠ W) : V 4 := by
  apply Classical.byContradiction
  intro v4
  apply ne
  exact zero_equal hu hw au aw u0 w0 u7 w7 (iff_of_true u3 w3)
    (iff_of_false (hu 3 u3).1 (hw 3 w3).1) (iff_of_false (hu 3 u3).2 (hw 3 w3).2)
    (iff_of_true (last_window hv uv v7 v4 (hu 3 u3).1 (hu 3 u3).2)
      (last_window hv wv v7 v4 (hw 3 w3).1 (hw 3 w3).2))


theorem zero_height (hu : Sparse U) (au : Avoid U) (u0 : U 0) (u7 : ¬ U 7) (u3 : U 3) :
    -2 ≤ height U ∧ height U ≤ -1 := by
  have u4 : ¬ U 4 := (hu 3 u3).1
  have u5 : ¬ U 5 := (hu 3 u3).2
  unfold height size
  by_cases u6 : U 6
  · have f : ∀ i, U i ↔ i = 0 ∨ i = 3 ∨ i = 6 :=
      fun i => by simpa [u3,u4,u5,u6] using zero_shape hu au u0 u7 i
    rw [mass_three _ (by decide) (by decide) (by decide) f,
        mass_three _ (by decide) (by decide) (by decide) f]
    decide
  · have f : ∀ i, U i ↔ i = 0 ∨ i = 3 :=
      fun i => by simpa [u3,u4,u5,u6] using zero_shape hu au u0 u7 i
    rw [mass_two _ (by decide) f,mass_two _ (by decide) f]
    decide

theorem seven_height (hv : Sparse V) (av : Avoid V) (v0 : ¬ V 0) (v7 : V 7) (v4 : V 4) :
    -2 ≤ height V ∧ height V ≤ -1 := by
  have v2 : ¬ V 2 := fun p => (hv 2 p).2 v4
  have v3 : ¬ V 3 := fun p => (hv 3 p).1 v4
  unfold height size
  by_cases v1 : V 1
  · have f : ∀ i, V i ↔ i = 7 ∨ i = 1 ∨ i = 4 :=
      fun i => by simpa [v1,v2,v3,v4] using seven_shape hv av v0 v7 i
    rw [mass_three _ (by decide) (by decide) (by decide) f,
        mass_three _ (by decide) (by decide) (by decide) f]
    decide
  · have f : ∀ i, V i ↔ i = 7 ∨ i = 4 :=
      fun i => by simpa [v1,v2,v3,v4] using seven_shape hv av v0 v7 i
    rw [mass_two _ (by decide) f,mass_two _ (by decide) f]
    decide

theorem near_center (p : -2 ≤ height U ∧ height U ≤ -1) (q : -2 ≤ height V ∧ height V ≤ -1) :
    winding U V = height V - height U := by
  unfold winding TenLocal.weight
  rw [TenLocal.norm_small (z := height V - height U) (by omega) (by omega)]
  split
  · omega
  · split <;> omega


theorem opposite_zero (hu : Sparse U) (hv : Sparse V) (hw : Sparse W) (hx : Sparse X)
    (uv : Pair U V) (vw : Pair V W) (wx : Pair W X) (xu : Pair X U)
    (au : Avoid U) (av : Avoid V) (aw : Avoid W) (ax : Avoid X)
    (u0 : U 0) (nu7 : ¬ U 7) (g : Gate U V) (h : Gate W V) (k : Gate W X) (l : Gate U X) :
    winding U V + winding V W + winding W X + winding X U = 0 := by
  by_cases ne : U = W
  · subst W
    have p := winding_reverse U V
    have q := winding_reverse U X
    omega
  by_cases ne' : V = X
  · subst X
    have p := winding_reverse U V
    have q := winding_reverse V W
    omega
  have ux := reverse_pair xu
  have wv := reverse_pair vw
  have v0 := uv.1 0 u0
  have x0 := ux.1 0 u0
  have w0 := (zero_edge vw av aw).resolve_left v0
  have v7 := (seven_edge uv au av).resolve_left nu7
  have x7 := (seven_edge ux au ax).resolve_left nu7
  have w7 := vw.1 7 v7
  have v2 := Gate.no_two hu hv hw uv wv au aw u0 w0 nu7 w7 v7 g h ne
  have x2 := Gate.no_two hu hx hw ux wx au aw u0 w0 nu7 w7 x7 l k ne
  have u5 := Gate.no_five hu hv hx uv ux av ax v0 x0 v7 x7 u0 g l ne'
  have w5 := Gate.no_five hw hv hx wv wx av ax v0 x0 v7 x7 w0 h k ne'
  have v3 := three_absent hu hv hw hx uv wv wx ux au av aw ax u0 w0 nu7 w7
    v0 x0 v7 x7 u5 w5 x2 ne ne'
  have x3 := three_absent hu hx hw hv ux wx wv uv au ax aw av u0 w0 nu7 w7
    x0 v0 x7 v7 u5 w5 v2 ne (Ne.symm ne')
  have u3 := force_three hu hv hx uv ux av ax v0 x0 v7 x7 u0 v2 x2 v3 x3 ne'
  have w3 := force_three hw hv hx wv wx av ax v0 x0 v7 x7 w0 v2 x2 v3 x3 ne'
  have v4 := force_four hu hv hw uv wv au aw u0 w0 nu7 w7 v7 u3 w3 ne
  have x4 := force_four hu hx hw ux wx au aw u0 w0 nu7 w7 x7 u3 w3 ne
  have a := zero_height hu au u0 nu7 u3
  have b := seven_height hv av v0 v7 v4
  have c := zero_height hw aw w0 w7 w3
  have d := seven_height hx ax x0 x7 x4
  rw [near_center a b,near_center b c,near_center c d,near_center d a]
  omega

end Xinghan.Ten
