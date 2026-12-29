import FiveGoal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}


abbrev Quad := Fin 4

def fourTag : Quad → Color
  | 0 => Color0
  | 1 => Color1
  | 2 => Color2
  | 3 => Color3

lemma tag_injective : Injective fourTag :=
  fun {a b} => (show ∀ a b, fourTag a = fourTag b → a = b by decide) a b

structure Flow4 (G : Hypermap D) (w : D → Quad) : Prop where
  active : ∀ x, w x ≠ 0
  edge : ∀ x, w (G.edge x) = -w x
  node : ∀ x, w x + w (G.node x) + w (G.node (G.node x)) = 0

def modFour (G : Hypermap D) (w : D → Quad) : Moves G Quad where
  e x t := t + w x
  n x t := t - w (G.node x)
  f _ t := t
  triangle x t := by rw [G.edgeK,add_sub_cancel_right]

variable [Fintype D] {w : D → Quad}

theorem cyclic_flat (h : G.PlainCubic) (hw : Flow4 G w) : (modFour G w).Flat := by
  constructor
  · refine return_two (fun x => G.plainP.mp h.plain x (Set.mem_univ x)) ?_
    intro x t
    change t + w x + w (G.edge x) = t
    rw [hw.edge,add_neg_cancel_right]
  · refine return_three (fun x => G.cubicP.mp h.cubic x (Set.mem_univ x)) ?_
    intro x t
    change t - w (G.node x) - w (G.node (G.node x)) -
      w (G.node (G.node (G.node x))) = t
    rw [G.cubic_eq h.cubic,sub_sub,sub_sub,←add_assoc,rotate_sum4 (hw.node x),sub_zero]
  · exact stay _
where
  rotate_sum4 {a b c : Quad} (e : a+b+c = 0) : b+c+a = 0 := by
    rw [add_comm _ a,← add_assoc,e]

theorem colour_cyclic (hp : G.Planar) (h : G.PlainCubic) (hw : Flow4 G w) :
    G.FourColorable := by
  obtain ⟨z,hz⟩ := (modFour G w).integrate hp (cyclic_flat h hw)
  refine ⟨fourTag ∘ z,?_,fun x => congrArg fourTag (hz.face x)⟩
  intro x e
  have he : z (G.edge x) = z x + w x := hz.edge x
  have heq := he.symm.trans (tag_injective e)
  apply hw.active x
  exact add_left_cancel (heq.trans (add_zero (z x)).symm)

end Xinghan.Plane
