import Closure
import Lower

/-!
# 观察工具的迁移
把观察者允许接入的环境写进问题。在同一组顶点名字上工作，
可以预留任意多的孤立点当作以后使用的新名字。以下只比较一个布尔读数。
-/

namespace Xinghan.Observer

open Xinghan.Reduction
open Xinghan.Boundary (Color Colorable)

variable {V : Type}

def empty (V : Type) : Graph V where
  edge _ _ := False
  symm h := h
  irr _ h := h

def union (G H : Graph V) : Graph V where
  edge x y := G.edge x y ∨ H.edge x y
  symm h := h.imp G.symm H.symm
  irr x h := h.elim (G.irr x) (H.irr x)

def star (G : Graph V) (v : V) : Graph V where
  edge x y := G.edge x y ∧ (x = v ∨ y = v)
  symm h := ⟨G.symm h.1,h.2.symm⟩
  irr x h := G.irr x h.1

theorem star_colorable (G : Graph V) (v : V) : Colorable (star G v).edge := by
  classical
  refine ⟨fun x => (decide (x = v),false),?_⟩
  rintro x y ⟨e,h|h⟩
  · subst x
    have hn : y ≠ v := by rintro rfl; exact G.irr _ e
    simp [hn]
  · subst y
    have hn : x ≠ v := by rintro rfl; exact G.irr _ e
    simp [hn]

theorem empty_colorable (V : Type) : Colorable (empty V).edge :=
  ⟨fun _ => (false,false),fun _ _ e => False.elim e⟩

/-- 外接环境 H 不变。只有两个拼接结果都有有限支撑且仍平面时，才比较各自能否着色。 -/
def SamePlanar (E F : Graph V) : Prop :=
  ∀ (H : Graph V) (s : List V), Colorable H.edge →
    Planar (union E H) → Supports (union E H) s →
    Planar (union F H) → Supports (union F H) s →
    (Colorable (union E H).edge ↔ Colorable (union F H).edge)

def Quiet : Prop :=
  ∀ (V : Type) (E F : Graph V), Colorable E.edge → Colorable F.edge → SamePlanar E F

theorem quiet_of_four (all : FourColor) : Quiet := by
  intro V E F _ _ H s _ p a q b
  exact iff_of_true (all V _ s p a) (all V _ s q b)

/-- 只需比较一个删点图和空图，接入同一颗星。 -/
theorem star_test {G : Graph V} {v : V} {s : List V}
    (p : Planar G) (hs : Supports G s)
    (ok : SamePlanar (cut G v) (empty V)) : Colorable G.edge := by
  have sub : Minor G (union (cut G v) (star G v)) :=
    .sub (fun _ _ h => h.elim And.left And.left)
  have sub' : Minor G (union (empty V) (star G v)) :=
    .sub (fun _ _ h => h.elim False.elim And.left)
  have a : Supports (union (cut G v) (star G v)) s :=
    ⟨hs.1,fun _ _ h => hs.2 _ _ (h.elim And.left And.left)⟩
  have b : Supports (union (empty V) (star G v)) s :=
    ⟨hs.1,fun _ _ h => hs.2 _ _ (h.elim False.elim And.left)⟩
  obtain ⟨c,hc⟩ := star_colorable G v
  obtain ⟨d,hd⟩ := (ok (star G v) s ⟨c,hc⟩ (planarMinor p sub) a
    (planarMinor p sub') b).mpr ⟨c,fun x y h => hc x y (h.resolve_left id)⟩
  refine ⟨d,?_⟩
  intro x y e
  apply hd
  by_cases h : x = v ∨ y = v
  · exact .inr ⟨e,h⟩
  · exact .inl ⟨e,fun hx => h (.inl hx),fun hy => h (.inr hy)⟩

theorem quiet_iff_four : Quiet ↔ FourColor := by
  refine ⟨?_,quiet_of_four⟩
  intro quiet
  apply four_iff_five.mpr
  intro V G s v t p hs _ _ ht n col _
  exact (double_iff ht n).mpr (star_test p hs (quiet V _ _ col (empty_colorable V)))

/-- 只准在四个既有顶点上添边，任何试验都同答。
    放开环境后，四个锚点构造能区分空图与完全图。 -/
theorem four_names :
    SamePlanar Lower.K4 (empty Color) ∧
    ¬ Boundary.SameFutures (fun _ => True) Lower.K4.edge (empty Color).edge := by
  constructor
  · have trivial (H : Graph Color) : Colorable H.edge := by
      refine ⟨id,?_⟩
      intro x y e he
      change x = y at he
      subst y
      exact H.irr _ e
    intro H _ _ _ _ _ _
    exact iff_of_true (trivial _) (trivial _)
  · intro same
    have profiles := Boundary.profiles_iff_futures.mpr same
    let q : Color → Color := fun _ => (false,false)
    have real : Boundary.Realizes (empty Color).edge (fun _ => True) q :=
      Boundary.realizes_iff.mpr ⟨q,fun _ _ e => False.elim e,fun _ _ => rfl⟩
    obtain ⟨c,hc,e⟩ := Boundary.realizes_iff.mp ((profiles q).mpr real)
    exact hc (false,false) (true,false) (by simp [Lower.K4])
      ((e _ trivial).trans (e _ trivial).symm)

end Xinghan.Observer
