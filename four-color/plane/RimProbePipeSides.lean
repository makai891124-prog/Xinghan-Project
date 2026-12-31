import RimProbePipeExtremum

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

variable {u v : Site G}

theorem oneBarrier.ends (p : oneBarrier G f i j U) :
    ∃ L R : Finset (Site G), oneBarrier G f i j L ∧ oneBarrier G f i j R ∧
      ∀ W, oneBarrier G f i j W → L ⊆ W ∧ W ⊆ R := by
  let A := Finset.univ.filter (oneBarrier G f i j)
  have z : A.Nonempty := ⟨U,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩⟩
  obtain ⟨L,a,b⟩ := Finset.exists_min_image A Finset.card z
  obtain ⟨R,c,d⟩ := Finset.exists_max_image A Finset.card z
  have l := (Finset.mem_filter.mp a).2
  have r := (Finset.mem_filter.mp c).2
  refine ⟨L,R,l,r,?_⟩
  intro W w
  have x := b (L ∩ W) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(l.nested w).1⟩)
  have y := d (R ∪ W) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(r.nested w).2⟩)
  have m : L ∩ W = L := Finset.eq_of_subset_of_card_le Finset.inter_subset_left x
  have n : R = R ∪ W := Finset.eq_of_subset_of_card_le Finset.subset_union_left y
  exact ⟨m.ge.trans Finset.inter_subset_right,Finset.subset_union_right.trans n.ge⟩

end Frontier

end Xinghan.Plane
