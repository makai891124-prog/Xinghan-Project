import Reduction

/-!
# 四个颜色确实有时缺一不可

以两位符号作为顶点，连接不同的任意两点。用顶点数排除禁子式，
再用同一计数原理排除三色。不需要搜索任何图或候选着色。
-/

namespace Xinghan.Lower

open Xinghan.Boundary (Color Colorable)
open Xinghan.Reduction

def K4 : Graph Color where
  edge x y := x ≠ y
  symm h := h.symm
  irr _ h := h rfl

theorem supported : Supports K4 palette :=
  ⟨palette_nd, fun x y _ => ⟨allColors x, allColors y⟩⟩

theorem four_vertices {xs : List Color} (h : xs.Nodup) : xs.length ≤ 4 :=
  h.length_le_of_subset (show xs ⊆ palette from fun x _ => allColors x)

theorem no_k5 (H : Graph Color) : ¬ K5 H := by
  rintro ⟨xs, len, edges⟩
  have nd : xs.Nodup := by
    apply edges.imp
    intro x y e eq
    subst y
    exact H.irr x e
  have := four_vertices nd
  omega

theorem no_k33 (H : Graph Color) : ¬ K33 H := by
  rintro ⟨l,r,ll,lr,hl,hr,cross⟩
  have nd : (l ++ r).Nodup := by
    refine List.nodup_append.mpr ⟨hl,hr,?_⟩
    intro x hx y hy eq
    subst y
    exact H.irr x (cross x x hx hy)
  have bound := four_vertices nd
  rw [List.length_append] at bound
  omega

/-- 缩边只会闲置顶点名，子式沿用同一顶点类型。 -/
theorem planar : Planar K4 :=
  fun H _ => ⟨no_k5 H, no_k33 H⟩

theorem four_colors : Colorable K4.edge :=
  ⟨id, fun _ _ e => e⟩

/-- 允许任意色名，色表不要求无重复项。 -/
theorem four_needed {A : Type} (names : List A) (c : Color → A)
    (uses : ∀ v, c v ∈ names)
    (legal : ∀ x y, K4.edge x y → c x ≠ c y) :
    4 ≤ names.length := by
  have nd : (palette.map c).Nodup :=
    List.pairwise_map.mpr (palette_nd.imp (fun {x y} e => legal x y e))
  have sub : palette.map c ⊆ names := by
    intro a ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    exact uses v
  have bound := nd.length_le_of_subset sub
  rw [List.length_map] at bound
  exact bound

theorem no_three {A : Type} (names : List A) (few : names.length ≤ 3) :
    ¬ ∃ c : Color → A, (∀ v, c v ∈ names) ∧ ∀ x y, K4.edge x y → c x ≠ c y := by
  rintro ⟨c,uses,legal⟩
  have := four_needed names c uses legal
  omega

theorem finite_lower {n : Nat} (c : Color → Fin n)
    (legal : ∀ x y, K4.edge x y → c x ≠ c y) : 4 ≤ n := by
  have all : ∀ v, c v ∈ List.finRange n := by
    intro v
    apply List.mem_iff_getElem.mpr
    exact ⟨(c v).val, by simp, by simp⟩
  simpa using four_needed _ c all legal

theorem sharp_example :
    Supports K4 palette ∧ Planar K4 ∧ Colorable K4.edge ∧
    ¬ ∃ c : Color → Fin 3, ∀ x y, K4.edge x y → c x ≠ c y := by
  refine ⟨supported, planar, four_colors, ?_⟩
  rintro ⟨c, legal⟩
  exact Nat.not_succ_le_self 3 (finite_lower c legal)

end Xinghan.Lower
