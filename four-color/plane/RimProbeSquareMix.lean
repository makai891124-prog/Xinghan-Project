import RimProbeSquareWord

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {R L : V → V → Prop} {a b c d x i j : V} {U S K W : Finset V}
variable {H J : Prop → Prop → Prop}
variable {u : Fin 4 → V} {f g : V → Hue}

def onePair (L : V → V → Prop) (u : Fin 4 → V) :=
  squareRows L (u 0) (u 1) (u 2) (u 3) True False ∨
  squareRows L (u 0) (u 1) (u 2) (u 3) False True

variable [Fintype V]

/-- At least one diagonal can be changed without disturbing the other pair. -/
lemma mix_square (s : diskOrderOn (allEdges L) u) (p : Kempe.Proper L f)
    (e : f ∘ u = oppositeSlots) : onePair L u := by
  obtain ⟨P,z,y⟩ := line_space s (sector_free L f) (sector_mem.mpr (connect_refl _)) e
  have live (i : Fin 4) : ∃ g, Kempe.Proper L g ∧
      g ∘ u = untilAt false (P i) oppositeSlots := by
    obtain ⟨g,r,v⟩ := y (P i) (fun _ _ h q => z.disk.eqv.trans q h)
    exact ⟨_,turns_keep p (sector_mem.mp r),v⟩
  have non : ¬P 0 1 := fun h => (by decide : (oppositeSlots 0).1 ≠ (oppositeSlots 1).1)
    (z.bit h)
  by_cases q : P 0 2
  · have n : ¬ P 1 3 := fun v => non (z.disk.flat (by decide) (by decide) (by decide) q v)
    have a : ¬ P 1 0 := fun v => non (z.disk.eqv.symm v)
    have b : ¬ P 1 2 := fun v => a (z.disk.eqv.trans v (z.disk.eqv.symm q))
    obtain ⟨g,h,r⟩ := live 1
    have val (i) : g (u i) = untilAt false (P 1) oppositeSlots i := congrFun r i
    right
    refine ⟨g,h,iff_false_intro ?_,iff_true_intro ?_⟩
    · rw [val,val,untilAt,untilAt,ite_eq_right a,ite_eq_right b]
      decide
    · rw [val,val,untilAt,untilAt,ite_eq_left (z.disk.eqv.refl 1),ite_eq_right n];rfl
  have d : ¬P 0 3 := fun h => (by decide : (oppositeSlots 0).1 ≠ (oppositeSlots 3).1)
    (z.bit h)
  obtain ⟨g,h,r⟩ := live 0
  have val (i) : g (u i) = untilAt false (P 0) oppositeSlots i := congrFun r i
  left
  refine ⟨g,h,iff_true_intro ?_,iff_false_intro ?_⟩
  · rw [val,val,untilAt,untilAt,ite_eq_left (z.disk.eqv.refl 0),ite_eq_right q];rfl
  · rw [val,val,untilAt,untilAt,ite_eq_right non,ite_eq_right d]
    decide

end Frontier

end Xinghan.Plane
