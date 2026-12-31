import RimProbePipeTurn

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

theorem FlatPrint.corner (p : FlatPrint R S G k) (h : G.Cubic) (d : D) :
    p.tag (G.node (G.node d)) = p.tag (G.edge d) := by
  have a := p.back (G.node (G.node d))
  rw [G.cubic_eq h] at a
  exact a.symm

lemma FlatPrint.other (p : FlatPrint R S G k) (d : D) :
    p.tag d ≠ p.tag (G.edge d) :=
  fun w => p.simple.diff _ _ (p.live d) (congrArg Subtype.val w)

theorem FlatPrint.split_site (p : FlatPrint R S G k) (h : G.Cubic) (e : D) :
    sourceAt G e ≠ targetAt G e := by
  intro t
  have v : G.edge e ∈ Finset.univ.filter
      (fun y => Xinghan.Plane.site G y = Xinghan.Plane.site G e) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,t.symm⟩
  rw [cubic_flags h] at v
  simp only [Finset.mem_insert,Finset.mem_singleton] at v
  rcases v with a|a|a
  · exact p.other e (congrArg p.tag a.symm)
  · have u := p.back (G.node (G.node e))
    rw [G.cubic_eq h,a] at u
    exact p.other (G.node (G.node e))
      (u.symm.trans (p.back (G.node e)).symm)
  have u := p.back e
  have z := congrArg G.edge a
  rw [p.draw.flip] at z
  have c := p.back (G.node e)
  rw [←z] at c
  exact p.other (G.node e) (c.symm.trans u.symm)

end Frontier

end Xinghan.Plane
