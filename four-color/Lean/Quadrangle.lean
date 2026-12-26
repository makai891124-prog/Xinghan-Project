import Boundary
import Kempe

/-!
# 四圈分割的拼接定理

四个公共顶点沿圈记作 p q r s。对角点 p,r 是否同色是一个问题，
q,s 是否同色是另一个问题。一般不能把两个问题的独立答案拼成一次回答。
若一侧有交替端点不交叉的性质，本文件证明可以让该侧一次换色，
从而只需另一侧能分别回答这两个问题。无需列出边界着色表。
两侧都不交叉时，两边都可独立选择回答每个问题的着色。
-/

namespace Xinghan.Quadrangle

open Xinghan.Boundary

variable {V : Type} {p q r s : V}
  {E F : V → V → Prop} {c d : V → Color}

def On (p r x : V) : Prop := x = p ∨ x = r

/-- 四条圈边用两条对角线间的完全二部关系表达，边的书写方向不限。 -/
def Rim (E : V → V → Prop) (p q r s : V) : Prop :=
  ∀ x y, On p r x → On q s y → Kempe.Adj E x y

structure Cut (E F : V → V → Prop) (p q r s : V) : Prop where
  shared : ∀ x, Seam E F x → On p r x ∨ On q s x
  left : Rim E p q r s
  right : Rim F p q r s

theorem Cut.turn (h : Cut E F p q r s) : Cut E F q p s r where
  shared x hx := (h.shared x hx).symm
  left x y hx hy := (h.left y x hy hx).symm
  right x y hx hy := (h.right y x hy hx).symm

theorem Rim.separates (h : Rim E p q r s) (hc : Proper E c)
    {x y : V} (hx : On p r x) (hy : On q s y) : c x ≠ c y := by
  rcases h x y hx hy with xy | yx
  · exact hc x y xy
  · exact (hc y x yx).symm

theorem on_pair {x y : V} (hx : On p r x) (hy : On p r y)
    (eq : c p = c r ↔ d p = d r) : c x = c y ↔ d x = d y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp
  · exact eq
  · exact ⟨fun h => (eq.mp h.symm).symm, fun h => (eq.mpr h.symm).symm⟩
  · simp

theorem match_both (h : Cut E F p q r s) (hc : Proper E c) (hd : Proper F d)
    (pr : c p = c r ↔ d p = d r) (qs : c q = c s ↔ d q = d s) :
    Colorable (Join E F) := by
  refine glue_iff.mpr ⟨c,d,hc,hd,?_⟩
  intro x y hx hy
  rcases h.shared x hx with xp | xq <;> rcases h.shared y hy with yp | yq
  · exact on_pair xp yp pr.symm
  · exact ⟨fun eq => False.elim (h.right.separates hd xp yq eq),
      fun eq => False.elim (h.left.separates hc xp yq eq)⟩
  · exact ⟨fun eq => False.elim (h.right.separates hd yp xq eq.symm),
      fun eq => False.elim (h.left.separates hc yp xq eq.symm)⟩
  · exact on_pair xq yq qs.symm

/-- 为一条对角线选两个不同的可用颜色，并避开另两种指定色。
    两端本来同色时，至多需要避开三种颜色。 -/
theorem partner (a b x y : Color) (bx : b ≠ x) (by' : b ≠ y) :
    ∃ t, t ≠ a ∧ (b = a ∨ b = t) ∧ t ≠ x ∧ t ≠ y := by
  by_cases e : b = a
  · obtain ⟨t, ta, tx, ty⟩ := Kempe.three_miss a x y
    exact ⟨t,ta,.inl e,tx,ty⟩
  · exact ⟨b,e,.inr rfl,bx,by'⟩

def Toggle (E : V → V → Prop) (c : V → Color) (p q r s : V) : Prop :=
  ∃ u, Proper E u ∧ (u p = u r ↔ c p ≠ c r) ∧ u q = c q ∧ u s = c s

/-- 从 p 出发换一个二色分量，若到不了 r，就翻转 p,r 的同色关系。 -/
theorem toggle_of_break (hc : Proper E c) {t : Color} (tp : t ≠ c p)
    (rmem : c r = c p ∨ c r = t)
    (pq : c p ≠ c q) (ps : c p ≠ c s) (tq : t ≠ c q) (ts : t ≠ c s)
    (stop : ¬ Kempe.Link E c (c p) t p r) :
    Toggle E c p q r s := by
  let U := Kempe.Link E c (c p) t p
  have pin : U p := .start (.inl rfl)
  have qout : ¬ U q := fun w => w.ends.elim (Ne.symm pq) (Ne.symm tq)
  have sout : ¬ U s := fun w => w.ends.elim (Ne.symm ps) (Ne.symm ts)
  have legal : Kempe.Proper E c := fun {x y} e => hc x y e
  have new := Kempe.swap_proper legal (Kempe.component_closed E c (c p) t p)
  refine ⟨Kempe.paint c (c p) t U, fun _ _ e => new e, ?_,
    Kempe.paint_out qout, Kempe.paint_out sout⟩
  rw [Kempe.paint_in pin, Kempe.paint_out stop]
  rcases rmem with h | h <;> simp [Kempe.flip, h, tp, Ne.symm tp]

/-- 两个二色组没有公共颜色。若两条路同时存在，其支撑必定不交。 -/
theorem toggle_either (hc : Proper E c) (rim : Rim E p q r s)
    (nc : Kempe.Noncrossing E p q r s) :
    Toggle E c p q r s ∨ Toggle E c q p s r := by
  have pq : c p ≠ c q := rim.separates hc (.inl rfl) (.inl rfl)
  have ps : c p ≠ c s := rim.separates hc (.inl rfl) (.inr rfl)
  have rq : c r ≠ c q := rim.separates hc (.inr rfl) (.inl rfl)
  have rs : c r ≠ c s := rim.separates hc (.inr rfl) (.inr rfl)
  obtain ⟨a,ap,rmem,aq,as'⟩ := partner (c p) (c r) (c q) (c s) rq rs
  obtain ⟨b,bq,smem,bp,ba⟩ := partner (c q) (c s) (c p) a ps.symm as'.symm
  by_cases path : Kempe.Link E c (c p) a p r
  · have br : b ≠ c r := rmem.elim (fun e => e.symm ▸ bp) (fun e => e.symm ▸ ba)
    refine .inr (toggle_of_break hc bq smem pq.symm rq.symm bp br ?_)
    intro path'
    refine nc ⟨_,_,path,path',?_⟩
    rintro x (xp|xa) (xq|xb)
    · exact pq (xp.symm.trans xq)
    · exact bp (xb.symm.trans xp)
    · exact aq (xa.symm.trans xq)
    · exact ba (xb.symm.trans xa)
  · exact .inl (toggle_of_break hc ap rmem pq ps aq as' path)

/-- 只需另一侧匹配一条未翻转的对角线。 -/
theorem match_one (h : Cut E F p q r s) (hc : Proper E c) (hd : Proper F d)
    (sw : Toggle E c p q r s) (qs : c q = c s ↔ d q = d s) :
    Colorable (Join E F) := by
  by_cases same : c p = c r ↔ d p = d r
  · exact match_both h hc hd same qs
  obtain ⟨u, hu, equiv, uq, us⟩ := sw
  refine match_both h hu hd (equiv.trans ?_) ?_
  · constructor
    · intro ne
      exact Classical.byContradiction
        (fun ne' => same ⟨fun e => (ne e).elim, fun e => (ne' e).elim⟩)
    · intro eq e
      exact same ⟨fun _ => eq, fun _ => e⟩
  · rw [uq, us]
    exact qs

def Agrees (F : V → V → Prop) (c : V → Color) (p r : V) : Prop :=
  ∃ d, Proper F d ∧ (c p = c r ↔ d p = d r)

/-- 两条对角线可以在 F 的不同合法着色中各自得到匹配。 -/
theorem quadrangle_iff (h : Cut E F p q r s)
    (nc : Kempe.Noncrossing E p q r s) :
    Colorable (Join E F) ↔
      ∃ c, Proper E c ∧ Agrees F c p r ∧ Agrees F c q s := by
  constructor
  · rintro ⟨c,hc⟩
    have f : Proper F c := fun x y e => hc x y (.inr e)
    exact ⟨c, fun x y e => hc x y (.inl e), ⟨c,f,Iff.rfl⟩, ⟨c,f,Iff.rfl⟩⟩
  · rintro ⟨c,hc,⟨d,hd,pr⟩,⟨u,hu,qs⟩⟩
    rcases toggle_either hc h.left nc with x | y
    · exact match_one h hc hu x qs
    · exact match_one h.turn hc hd y pr

/-- 单独指定这条对角线同色或异色，两种要求都可实现。 -/
def Flexible (F : V → V → Prop) (p r : V) : Prop :=
  (∃ d, Proper F d ∧ d p = d r) ∧ (∃ d, Proper F d ∧ d p ≠ d r)

theorem Flexible.agrees (hf : Flexible F p r) (c : V → Color) : Agrees F c p r := by
  by_cases eq : c p = c r
  · obtain ⟨d, hd, same⟩ := hf.1
    exact ⟨d, hd, fun _ => same, fun _ => eq⟩
  · obtain ⟨d, hd, diff⟩ := hf.2
    exact ⟨d, hd, fun h => (eq h).elim, fun h => (diff h).elim⟩

theorem Toggle.flexible (hc : Proper E c) (sw : Toggle E c p q r s) :
    Flexible E p r := by
  obtain ⟨u,hu,equiv,_,_⟩ := sw
  by_cases eq : c p = c r
  · exact ⟨⟨c,hc,eq⟩,⟨u,hu,fun eu => equiv.mp eu eq⟩⟩
  · exact ⟨⟨u,hu,equiv.mpr eq⟩,⟨c,hc,eq⟩⟩

theorem of_flexible (h : Cut E F p q r s)
    (nc : Kempe.Noncrossing E p q r s)
    (he : Colorable E) (pr : Flexible F p r) (qs : Flexible F q s) :
    Colorable (Join E F) := by
  obtain ⟨c,hc⟩ := he
  exact (quadrangle_iff h nc).mpr ⟨c,hc,pr.agrees c,qs.agrees c⟩

theorem Cut.reverse (h : Cut E F p q r s) : Cut F E p q r s where
  shared x hx := h.shared x hx.symm
  left := h.right
  right := h.left

def Compatible (E F : V → V → Prop) (p r : V) : Prop :=
  ∃ c, Proper E c ∧ Agrees F c p r

/--
若两侧都有交替端点不交叉的性质，只须逐条对角线找到相容着色。
第一条的见证可以与第二条的见证在两侧都不同。
-/
theorem independent_iff (h : Cut E F p q r s)
    (ncE : Kempe.Noncrossing E p q r s) (ncF : Kempe.Noncrossing F p q r s) :
    Colorable (Join E F) ↔ Compatible E F p r ∧ Compatible E F q s := by
  constructor
  · intro ok
    obtain ⟨c,hc,x,y⟩ := (quadrangle_iff h ncE).mp ok
    exact ⟨⟨c,hc,x⟩,⟨c,hc,y⟩⟩
  · rintro ⟨⟨c,hc,d,hd,pr⟩,⟨u,hu,v,hv,qs⟩⟩
    rcases toggle_either hc h.left ncE with x | y
    · have both := x.flexible hc
      have rev := (quadrangle_iff h.reverse ncF).mpr
        ⟨v,hv,both.agrees v,u,hu,qs.symm⟩
      obtain ⟨w,hw⟩ := rev
      exact ⟨w, fun x y e => hw x y e.symm⟩
    · exact match_one h.turn hc hd y pr

end Xinghan.Quadrangle
