import Kempe

/-!
# 同图上追踪二色分量

固定图和操作的起点。即使起点不在指定色对里，交换也有定义，此时它什么都不做。
先证明任意逐点换位都保持两张二色子图；再用分量封闭性确保合法着色仍然合法。
-/

namespace Xinghan.Kempe

universe u
variable {V : Type u} {E : V → V → Prop} {c : V → Color}

/-- 每次都按当前着色，重新求出从 x 可达的整个 ab 分量。 -/
noncomputable def switchAt (E : V → V → Prop) (c : V → Color) (a b : Color) (x : V) :
    V → Color := paint c a b (Link E c a b x)

theorem switchAt_proper (hc : Proper E c) (a b : Color) (x : V) :
    Proper E (switchAt E c a b x) :=
  swap_proper hc (component_closed E c a b x)

theorem flip_eq_iff (a b i j : Color) : flip a b i = j ↔ i = flip a b j := by
  constructor
  · intro h
    rw [← h,flip_flip]
  · intro h
    rw [h,flip_flip]

theorem flip_right (a b : Color) : flip a b b = a := by
  by_cases eq : b = a <;> simp [flip,eq]

theorem flip_left (a b : Color) : flip a b a = b := by simp [flip]

theorem two_paint_iff (c : V → Color) (a b : Color) (U : V → Prop) (i : V) :
    Two (paint c a b U) a b i ↔ Two c a b i := by
  unfold Two
  by_cases ui : U i
  · rw [paint_in ui,flip_eq_iff,flip_eq_iff a b (c i) b,flip_left,flip_right,or_comm]
  · rw [paint_out ui]

theorem outside_paint_iff {a b d : Color} (ad : a ≠ d) (bd : b ≠ d)
    (c : V → Color) (U : V → Prop) (i : V) :
    paint c a b U i = d ↔ c i = d := by
  by_cases ui : U i
  · rw [paint_in ui,flip_eq_iff]
    simp [flip,ad.symm,bd.symm]
  · rw [paint_out ui]

theorem link_paint_iff (E : V → V → Prop) (c : V → Color) (a b : Color)
    (U : V → Prop) (i j : V) :
    Link E (paint c a b U) a b i j ↔ Link E c a b i j := by
  have same : Two (paint c a b U) a b = Two c a b :=
    funext fun x => propext (two_paint_iff c a b U x)
  unfold Link
  rw [same]

theorem link_other_paint_iff {a b d e : Color}
    (ad : a ≠ d) (ae : a ≠ e) (bd : b ≠ d) (be : b ≠ e)
    (E : V → V → Prop) (c : V → Color) (U : V → Prop) (i j : V) :
    Link E (paint c a b U) d e i j ↔ Link E c d e i j := by
  have same : Two (paint c a b U) d e = Two c d e := by
    funext x
    apply propext
    unfold Two
    rw [outside_paint_iff ad bd,outside_paint_iff ae be]
  unfold Link
  rw [same]

theorem link_switchAt_iff (E : V → V → Prop) (c : V → Color) (a b : Color)
    (x i j : V) : Link E (switchAt E c a b x) a b i j ↔ Link E c a b i j :=
  link_paint_iff E c a b _ i j

theorem link_other_switchAt_iff {a b d e : Color}
    (ad : a ≠ d) (ae : a ≠ e) (bd : b ≠ d) (be : b ≠ e)
    (E : V → V → Prop) (c : V → Color) (x i j : V) :
    Link E (switchAt E c a b x) d e i j ↔ Link E c d e i j :=
  link_other_paint_iff ad ae bd be E c _ i j

theorem paint_twice (c : V → Color) (a b : Color) (U : V → Prop) :
    paint (paint c a b U) a b U = c := by
  funext i
  by_cases ui : U i
  · rw [paint_in ui,paint_in ui,flip_flip]
  · rw [paint_out ui,paint_out ui]

theorem switchAt_twice (E : V → V → Prop) (c : V → Color) (a b : Color) (x : V) :
    switchAt E (switchAt E c a b x) a b x = c := by
  have same : Link E (switchAt E c a b x) a b x = Link E c a b x :=
    funext fun j => propext (link_switchAt_iff E c a b x x j)
  change paint (switchAt E c a b x) a b (Link E (switchAt E c a b x) a b x) = c
  rw [same]
  exact paint_twice c a b _

/-- 限制到同图的全体合法着色以后，逆映射仍是同一个动作。 -/
abbrev Coloring (E : V → V → Prop) := { c : V → Color // Proper E c }

noncomputable def switchColoring (E : V → V → Prop) (a b : Color) (x : V)
    (f : Coloring E) : Coloring E :=
  ⟨switchAt E f.val a b x, switchAt_proper f.property a b x⟩

theorem switchColoring_twice (E : V → V → Prop) (a b : Color) (x : V) (f : Coloring E) :
    switchColoring E a b x (switchColoring E a b x f) = f :=
  Subtype.ext (switchAt_twice E f.val a b x)

theorem switchColoring_bijective (E : V → V → Prop) (a b : Color) (x : V) :
    Function.Injective (switchColoring E a b x) ∧
    ∀ g : Coloring E, ∃ f : Coloring E, switchColoring E a b x f = g := by
  constructor
  · intro f g h
    simpa only [switchColoring_twice] using congrArg (switchColoring E a b x) h
  · exact fun g => ⟨_,switchColoring_twice E a b x g⟩

/-! ## 同时重命名输入色与动作用到的颜色 -/

variable {f : Color → Color}

theorem relabel_proper (hf : Function.Injective f) (hc : Proper E c) :
    Proper E (f ∘ c) :=
  fun {_ _} e eq => hc e (hf eq)

theorem flip_relabel (hf : Function.Injective f) (a b i : Color) :
    flip (f a) (f b) (f i) = f (flip a b i) := by
  by_cases ia : i = a
  · rw [ia,flip_left,flip_left]
  by_cases ib : i = b
  · rw [ib,flip_right,flip_right]
  have fa : f i ≠ f a := fun e => ia (hf e)
  have fb : f i ≠ f b := fun e => ib (hf e)
  simp [flip,ia,ib,fa,fb]

theorem link_relabel_iff (hf : Function.Injective f)
    (E : V → V → Prop) (c : V → Color) (a b : Color) (i j : V) :
    Link E (f ∘ c) (f a) (f b) i j ↔ Link E c a b i j := by
  have same : Two (f ∘ c) (f a) (f b) = Two c a b := by
    funext x
    apply propext
    exact ⟨fun h => h.imp (fun e => hf e) (fun e => hf e), fun h => h.imp (congrArg f) (congrArg f)⟩
  unfold Link
  rw [same]

theorem paint_relabel (hf : Function.Injective f)
    (c : V → Color) (a b : Color) (U : V → Prop) :
    paint (f ∘ c) (f a) (f b) U = f ∘ paint c a b U := by
  funext i
  rw [Function.comp_apply]
  by_cases ui : U i
  · rw [paint_in ui,paint_in ui,Function.comp_apply,flip_relabel hf]
  · rw [paint_out ui,paint_out ui,Function.comp_apply]

theorem switchAt_relabel (hf : Function.Injective f)
    (E : V → V → Prop) (c : V → Color) (a b : Color) (x : V) :
    switchAt E (f ∘ c) (f a) (f b) x = f ∘ switchAt E c a b x := by
  have same : Link E (f ∘ c) (f a) (f b) x = Link E c a b x :=
    funext fun j => propext (link_relabel_iff hf E c a b x j)
  unfold switchAt
  rw [same,paint_relabel hf]

end Xinghan.Kempe
