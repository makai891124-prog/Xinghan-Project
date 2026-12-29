import Atlas
import FourColor.Cube

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

variable {D : Type} [Fintype D] {G : Hypermap D}


/-- Three incident colours sum to zero and are nonzero. In the Klein
    group this says that each of the three directions occurs once. -/
structure Tait (G : Hypermap D) (a : D → Color) : Prop where
  crosses : ∀ x, a (G.edge x) = a x
  positive : ∀ x, a x ≠ Color0
  balance : ∀ x, addc (a (G.node (G.node x))) (a (G.node x)) = a x

omit [Fintype D] in
lemma Tait.apart {a : D → Color} (h : Tait G a) (x : D) :
    a (G.node x) ≠ a x := by
  intro bad
  have hb := h.balance x
  rw [bad] at hb
  apply h.positive (G.node (G.node x))
  rw [← addcK (a (G.node (G.node x))) (a x),hb,addcc]

def spin (G : Hypermap D) (a : D → Color) : Moves G Color where
  e x := addc (a x)
  n x := addc (a (G.node x))
  f _ t := t
  triangle x t := by rw [G.edgeK,addKc]

theorem flat_spin (h : G.PlainCubic) {a : D → Color}
    (ha : Tait G a) : (spin G a).Flat := by
    constructor
    · refine return_two (fun x => G.plainP.mp h.plain x (Set.mem_univ x)) ?_
      intro x t
      change addc (a (G.edge x)) (addc (a x) t) = t
      rw [ha.crosses,addKc]
    · refine return_three (fun x => G.cubicP.mp h.cubic x (Set.mem_univ x)) ?_
      intro x t
      change addc (a (G.node (G.node (G.node x))))
        (addc (a (G.node (G.node x))) (addc (a (G.node x)) t)) = t
      rw [(G.cubicP.mp h.cubic x (Set.mem_univ x)).1,
        addcA (a (G.node (G.node x))),ha.balance,addKc]
    · exact stay _

theorem integrate_tait (hp : G.Planar) (h : G.PlainCubic) {a : D → Color}
    (ha : Tait G a) : G.FourColorable := by
  obtain ⟨s,hs⟩ := (spin G a).integrate hp (flat_spin h ha)
  refine ⟨s,?_,hs.face⟩
  intro x bad
  have eq : s (G.edge x) = addc (a x) (s x) := hs.edge x
  apply ha.positive x
  rw [← addcK (a x) (s x),← eq,bad,addcc]

theorem derive_tait (h : G.PlainCubic) {k : D → Color} (hk : G.Coloring k) :
    Tait G (fun x => addc (k x) (k (G.edge x))) := by
  have rotate (x : D) : k (G.edge (G.node x)) = k x := by
    rw [← hk.2 (G.edge (G.node x)),G.nodeK]
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [G.plain_eq h.plain,addcC]
  · intro x hx
    exact hk.1 x ((addc_eq0 _ _).mp hx).symm
  · intro x
    have prev : k (G.edge x) = k (G.node (G.node x)) := by
      have hh := rotate (G.node (G.node x))
      rw [(G.cubicP.mp h.cubic x (Set.mem_univ x)).1] at hh
      exact hh
    rw [rotate,rotate,prev,← addcA,addKc,addcC]

theorem tait_iff (hp : G.Planar) (h : G.PlainCubic) :
    G.FourColorable ↔ ∃ a, Tait G a := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨_,derive_tait h hk⟩
  · rintro ⟨a,ha⟩
    exact integrate_tait hp h ha

end Xinghan.Plane
