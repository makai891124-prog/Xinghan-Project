import SmallerJoin

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

variable {c d e h l : V} {f : V → Hue}

def bothAway (R : V → V → Prop) (x i : V) := omitAt (omitAt R x) i

structure TwoJoins (R : V → V → Prop) (x i a b e h : V) : Prop where
  xi : R x i
  xa : R x a
  xb : R x b
  ia : R i a
  ib : R i b
  ab : ¬ R a b
  ie : R i e
  ih : R i h
  eh : ¬ R e h
  left : residual x a b e
  right : residual x a b h

def exteriorRow (R : V → V → Prop) (x i a b e h : V) (f : V → Hue) :=
  ProperOn (bothAway R x i) f ∧ f a = f b ∧ f e = f h

theorem two_joins_colour (z : CriticalNet R S) (k : TwoJoins R x i a b e h) :
    ∃ f, exteriorRow R x i a b e h f := by
  let J := joinedGraph R x a b
  obtain ⟨u,v,t⟩ := joined_smaller z.simple z.drawn z.names k.xa k.xb
  have ni : residual x a b i :=
    ⟨(z.simple.diff _ _ k.xi).symm,z.simple.diff _ _ k.ia,z.simple.diff _ _ k.ib⟩
  have le := residual_edge ni k.left z.simple k.ie
  have lh := residual_edge ni k.right z.simple k.ih
  have no : ¬ J e h := mt (residual_only k.left k.right) k.eh
  obtain ⟨r,d,s⟩ := joined_smaller u v t le lh
  have small : (S.erase x).erase i ⊂ S :=
    ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _),fun q =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp (q (z.names _ _ k.xi).1)).2).1 rfl⟩
  obtain ⟨g,m⟩ := palette_iff.mp (z.smaller small r d s)
  let y := g ∘ pinch i e h
  obtain ⟨p,j⟩ := joined_supplies u no (f:=g) m
  refine ⟨y ∘ pinch x a b,?_,congrArg y (join_equal _ _ _),?_⟩
  · have fixed (l : V) (n : l ≠ i) : pinch x a b l ≠ i := by
      rw [pinch_eq]
      split
      · exact ni.2.1.symm
      · exact n
    intro l o w
    refine p _ _ ⟨fixed _ w.1,fixed _ w.2.1,?_,l,o,w.2.2,rfl,rfl⟩
    exact pinch_keeps z.simple w.2.2.1 w.2.2.2.1 k.ab w.2.2.2.2
  · rw [comp_apply,comp_apply,residual_fixed k.left,residual_fixed k.right]
    exact j

end Xinghan.Plane
