import RimProbeGlue

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {R L : V → V → Prop} {a b c d x i j : V} {U S K W : Finset V}
variable {H J : Prop → Prop → Prop}
variable {u : Fin 4 → V} {f g : V → Hue}
variable {Q : V → V → Prop}

lemma agree_square (h : SquareBand L u) (t : SquareBand Q u)
    (p : Kempe.Proper L f) (q : Kempe.Proper Q g)
    (ac : f (u 0) = f (u 2) ↔ g (u 0) = g (u 2))
    (bd : f (u 1) = f (u 3) ↔ g (u 1) = g (u 3)) :
    agreeOn (fourSet u) f g := by
  have ab := iff_of_false (p h.first) (q t.first)
  have bc := iff_of_false (p h.second) (q t.second)
  have cd := iff_of_false (p h.third) (q t.third)
  have da := iff_of_false (p h.close) (q t.close)
  have rev {i j} (z : f i = f j ↔ g i = g j) : f j = f i ↔ g j = g i :=
    ⟨fun e => (z.mp e.symm).symm,fun e => (z.mpr e.symm).symm⟩
  intro i m j v
  rcases four_mem.mp m with rfl|rfl|rfl|rfl <;>
    rcases four_mem.mp v with rfl|rfl|rfl|rfl <;>
    first | exact iff_of_true rfl rfl | assumption | (apply rev; assumption)

variable [Fintype V]

lemma SquareBand.pairs (z : CriticalNet R S) (h : SquareBand R u) (g : Injective u)
    (side : U ⊆ S \ fourSet u) (hu : U.Nonempty) (hv : (S \ (U ∪ fourSet u)).Nonempty)
    (q : fence R U (fourSet u)) :
    BothWays (squareRows (outOf R U) (u 0) (u 1) (u 2) (u 3)) := by
  obtain ⟨x,Q,e⟩ := h.cap z g side hu hv q
  exact e.ways z (h.far side)

/-- A four-cycle cannot separate a critical graph. -/
theorem no_square_fence (z : CriticalNet R S) (h : SquareBand R u)
    (g : Injective u) : ¬ separatedBy R S (fourSet u) := by
  rintro ⟨U,side,hu,hv,q⟩
  let W := S \ (U ∪ fourSet u)
  have far : W ⊆ S \ fourSet u := by
    intro v w
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp w
    exact Finset.mem_sdiff.mpr ⟨a,fun n => b (Finset.mem_union_right _ n)⟩
  have back : (S \ (W ∪ fourSet u)).Nonempty := by
    obtain ⟨i,k⟩ := hu
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp (side k)
    have v : i ∉ W := fun d => (Finset.mem_sdiff.mp d).2 (Finset.mem_union_left _ k)
    exact ⟨i,Finset.mem_sdiff.mpr ⟨a,mt Finset.mem_union.mp (not_or.mpr ⟨v,b⟩)⟩⟩
  obtain ⟨s,t,⟨f,p,i,j⟩,⟨r,w,k,l⟩⟩ := shared_pair (h.pairs z g side hu hv q)
    (h.pairs z g far hv back (complement_fence z q))
  exact glue_fence z q p w (agree_square (h.far side) (h.far far) p w
    (i.trans k.symm) (j.trans l.symm))

end Frontier

end Xinghan.Plane
