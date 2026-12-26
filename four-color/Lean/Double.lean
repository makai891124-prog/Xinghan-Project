import Kempe

/-!
# 五邻点的第二次交换

五边界按 p q r s t 排列，已有颜色为 A B A C D。在两条阻挡路都存在时，
试着先交换 p 所在的 AC 分量 U，再交换 r 所在的旧 AD 分量 W 剩下的 W ∖ U。
两个分量可能有公共的 A 点。第一步使它们变成 C 点，故第二步须把它们剔除。

不交叉只用两次，均作为显式假设。没有引入从平面嵌入到不交叉的公理。
-/

namespace Xinghan.Kempe

universe u
variable {V : Type u} {E : V → V → Prop} {c : V → Color}
  {a b d : Color} {U W : V → Prop} {p q r s t : V}

def residual (W U : V → Prop) (x : V) : Prop := W x ∧ ¬ U x

/-- 只问 U 里的 b 点与 W 里的 d 点是否有边相接。 -/
def Contact (E : V → V → Prop) (c : V → Color) (b d : Color)
    (U W : V → Prop) : Prop :=
  ∃ x y, U x ∧ c x = b ∧ W y ∧ c y = d ∧ Adj E x y

/-- 第一轮之后 W ∖ U 仍是完整 ad 分量之并的充要条件。
    这是关于指定第二步的精确判据，不是关于所有可能的第二步。 -/
theorem residual_closed_iff (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hu : Closed E c a b U) (hw : Closed E c a d W) :
    Closed E (paint c a b U) a d (residual W U) ↔ ¬ Contact E c b d U W := by
  constructor
  · rintro h ⟨x,y,ux,bx,wy,dy,e⟩
    have uy : ¬ U y := by
      intro h'
      rcases hu.inside h' with ay | by'
      · exact had (ay.symm.trans dy)
      · exact hbd (by'.symm.trans dy)
    have fresh : Two (paint c a b U) a d x := by
      left
      rw [paint_in ux, bx]
      simp [flip, hab.symm]
    exact (h.next ⟨wy,uy⟩ e.symm fresh).2 ux
  · intro sep
    constructor
    · rintro x ⟨wx,ux⟩
      unfold Two
      rw [paint_out ux]
      exact hw.inside wx
    · rintro x y ⟨wx,ux⟩ e ty
      by_cases uy : U y
      · rcases hu.inside uy with ay | by'
        · have cy : paint c a b U y = b := by
            rw [paint_in uy, ay]
            simp [flip]
          rcases ty with ay' | dy'
          · exact (hab (ay'.symm.trans cy)).elim
          · exact (hbd (cy.symm.trans dy')).elim
        · rcases hw.inside wx with ax | dx
          · exact (ux (hu.next uy e.symm (Or.inl ax))).elim
          · exact (sep ⟨y,x,uy,by',wx,dx,e.symm⟩).elim
      · unfold Two at ty
        rw [paint_out uy] at ty
        exact ⟨hw.next wx e ty, uy⟩

/-- 固定一个旧着色和边界段 p r s t 的两次交换。 -/
def Clash (E : V → V → Prop) (c : V → Color) (p r s t : V) : Prop :=
  Contact E c (c s) (c t) (Link E c (c p) (c s) p) (Link E c (c p) (c t) r)

def DoubleReady (E : V → V → Prop) (c : V → Color) (p q r s t : V) : Prop :=
  let U := Link E c (c p) (c s) p
  let W := Link E c (c p) (c t) r
  let first := paint c (c p) (c s) U
  Closed E first (c p) (c t) (residual W U) ∧
  Missing (FiveN p q r s t) (paint first (c p) (c t) (residual W U)) (c p)

theorem DoubleReady.fill (h : DoubleReady E c p q r s t) (hc : Proper E c) :
    Fillable E (FiveN p q r s t) := by
  have first := swap_proper hc (component_closed E c (c p) (c s) p)
  exact ⟨_, insert_iff.mpr ⟨swap_proper first h.1, h.2⟩⟩

/-- 两个不交叉前提只用于排除 p 到 s 和 r 到 t 的相应二色路。 -/
theorem five_side_breaks (hd : Distinct c p q s t) (same : c r = c p)
    (hn₁ : Noncrossing E p q s t) (hn₂ : Noncrossing E q r s t)
    (qs : Link E c (c q) (c s) q s) (qt : Link E c (c q) (c t) q t) :
    (¬ Link E c (c p) (c s) p s) ∧ (¬ Link E c (c p) (c t) r t) := by
  have h' : Distinct c q r s t := by
    constructor
    · rw [same]
      exact hd.pq.symm
    · exact hd.qr
    · exact hd.qs
    · rw [same]
      exact hd.pr
    · rw [same]
      exact hd.ps
    · exact hd.rs
  constructor
  · exact fun ps => hn₁ (opposed_links_disjoint hd ps qt)
  · intro rt
    rw [← same] at rt
    exact hn₂ (opposed_links_disjoint h' qs rt)

/-- 先保留已经证明的两条断路，再检查第二步所需的唯一边界干扰。 -/
theorem double_ready_iff (hd : Distinct c p q s t) (same : c r = c p)
    (rs : Adj E r s) (ps : ¬ Link E c (c p) (c s) p s)
    (rt : ¬ Link E c (c p) (c t) r t) :
    DoubleReady E c p q r s t ↔ ¬ Clash E c p r s t := by
  let U := Link E c (c p) (c s) p
  let W := Link E c (c p) (c t) r
  let first := paint c (c p) (c s) U
  have hu : Closed E c (c p) (c s) U := component_closed _ _ _ _ _
  have hw : Closed E c (c p) (c t) W := component_closed _ _ _ _ _
  have test := residual_closed_iff hd.pr hd.ps hd.rs hu hw
  refine ⟨fun h => test.mp h.1, fun sep => ⟨test.mpr sep, ?_⟩⟩
  have up : U p := Walk.start (.inl rfl)
  have uq : ¬ U q := by
    intro x
    rcases hu.inside x with e | e
    · exact hd.pq e.symm
    · exact hd.qr e
  have ur : ¬ U r := fun x => ps (hu.next x rs (.inr rfl))
  have ut : ¬ U t := by
    intro x
    rcases hu.inside x with e | e
    · exact hd.ps e.symm
    · exact hd.rs e.symm
  have ep : first p = c s := by
    unfold first
    rw [paint_in up]
    simp [flip]
  have eq : first q = c q := paint_out uq
  have er : first r = c p := (paint_out ur).trans same
  have es : first s = c s := paint_out ps
  have et : first t = c t := paint_out ut
  have wr : W r := Walk.start (.inl same)
  apply (paint_free_iff hd.ps).mpr
  constructor
  · rintro x ((h|h|h|h)|h) e <;> subst x
    · exact (hd.pr (e.symm.trans ep)).elim
    · exact (hd.pq (e.symm.trans eq)).elim
    · exact (hd.pr (e.symm.trans es)).elim
    · exact (hd.ps (e.symm.trans et)).elim
    · exact ⟨wr, ur⟩
  · rintro x ((h|h|h|h)|h) e <;> subst x
    · exact (hd.rs (ep.symm.trans e)).elim
    · exact (hd.qs (eq.symm.trans e)).elim
    · exact (hd.rs (es.symm.trans e)).elim
    · exact fun x => rt x.1
    · exact (hd.ps (er.symm.trans e)).elim

/-- 完整的两步分支。前两项给出具体的换色证书。
    最后一项给出本策略停下来的三件证据。 -/
theorem five_alternatives (rim : Rim E p q r s t)
    (hd : Distinct c p q s t) (same : c r = c p)
    (hn₁ : Noncrossing E p q s t) (hn₂ : Noncrossing E q r s t) :
    CanFree E c (FiveN p q r s t) ∨ DoubleReady E c p q r s t ∨
    (Link E c (c q) (c s) q s ∧ Link E c (c q) (c t) q t ∧ Clash E c p r s t) := by
  by_cases qs : Link E c (c q) (c s) q s
  · by_cases qt : Link E c (c q) (c t) q t
    · obtain ⟨ps,rt⟩ := five_side_breaks hd same hn₁ hn₂ qs qt
      by_cases hit : Clash E c p r s t
      · exact .inr (.inr ⟨qs,qt,hit⟩)
      · exact .inr (.inl ((double_ready_iff hd same rim.rs ps rt).mpr hit))
    · exact .inl (five_free_of_break hd same (.inr qt))
  · exact .inl (five_free_of_break hd same (.inl qs))

/-- 双路与接触是无法补中心的必要条件。逆命题没有从这里得到。 -/
theorem five_or_clash (hc : Proper E c) (rim : Rim E p q r s t)
    (hd : Distinct c p q s t) (same : c r = c p)
    (hn₁ : Noncrossing E p q s t) (hn₂ : Noncrossing E q r s t) :
    Fillable E (FiveN p q r s t) ∨
    (Link E c (c q) (c s) q s ∧ Link E c (c q) (c t) q t ∧ Clash E c p r s t) := by
  rcases five_alternatives rim hd same hn₁ hn₂ with one | two | obstruction
  · exact .inl (one.fill hc)
  · exact .inl (two.fill hc)
  · exact .inr obstruction

theorem five_double (hc : Proper E c) (rim : Rim E p q r s t)
    (hd : Distinct c p q s t) (same : c r = c p)
    (hn₁ : Noncrossing E p q s t) (hn₂ : Noncrossing E q r s t)
    (sep : ¬ Clash E c p r s t) :
    Fillable E (FiveN p q r s t) :=
  (five_or_clash hc rim hd same hn₁ hn₂).resolve_right (fun h => sep h.2.2)

end Xinghan.Kempe
