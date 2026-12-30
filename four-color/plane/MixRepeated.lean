import MixQuartet

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {I : Type} {a b c d e : I} {R B : I → I → Prop}
variable {f : I → I → I → Pairing.Bit}


lemma no_repeat (r : Routes R f) (s : Routes B f) (z : Incompatible R B)
    (t : TriangleLaw f) (k : FiveApart a b c d e)
    (p : Leg R f a b c d) (q : Leg R f a b c e) : False := by
  obtain ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩ := k
  have b := leg_forced r s z t ⟨ab,ad,ae,bd,be,de⟩ p.1 (p.2.2.symm.trans q.2.2)
  rcases s.split _ _ _ _ ⟨bc,bd,be,cd,ce,de⟩ with m|m|m
  · exact z _ _ b m.2.1
  · exact z _ _ q.2.1 m.2.1
  exact z _ _ p.2.1 m.2.1

lemma two_routes (r : Routes R f) (s : Routes B f) (z : Incompatible R B)
    (t : TriangleLaw f) (k : FiveApart a b c d e)
    (p : Leg R f a b c d) (q : Leg B f a c b d) : False := by
  have h := k
  obtain ⟨⟨ab,ac,ad,bc,bd,cd⟩,ae,be,ce,de⟩ := h
  have k' : FiveApart a c b d e := ⟨⟨ac,ab,ad,bc.symm,cd,bd⟩,ae,ce,be,de⟩
  have w : Different a b c e := ⟨ab,ac,ae,bc,be,ce⟩
  rcases r.split _ _ _ _ w with i|i|i
  · exact no_repeat r s z t k p i
  · exact z _ _ i.1 q.1
  rcases s.split _ _ _ _ w with j|j|j
  · exact z _ _ p.1 j.1
  · exact no_repeat s r z.swap t k' q j
  exact z _ _ i.1 j.1

lemma one_route (r : Routes R f) (s : Routes B f) (z : Incompatible R B)
    (t : TriangleLaw f) (k : FiveApart a b c d e)
    (p : Leg R f a b c d) : False := by
  rcases s.split _ _ _ _ k.1 with i|i|i
  · exact z _ _ p.1 i.1
  · exact two_routes r s z t k p i
  have k' : FiveApart a b d c e := by grind [FiveApart,Different]
  exact two_routes r s z t k' (p.flip r) i

theorem common_pair (r : Routes R f) (s : Routes B f)
    (t : TriangleLaw f) (k : FiveApart a b c d e) :
    ∃ i j, R i j ∧ B i j := by
  by_contra n
  have z : Incompatible R B := fun i j l m => n ⟨i,j,l,m⟩
  rcases r.split _ _ _ _ k.1 with i|i|i
  · exact one_route r s z t k i
  · have k' : FiveApart a c b d e := by grind [FiveApart,Different]
    exact one_route r s z t k' i
  have k' : FiveApart a d b c e := by grind [FiveApart,Different]
  exact one_route r s z t k' i

end Marginal

end Xinghan.Plane
