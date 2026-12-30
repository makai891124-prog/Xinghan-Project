import RimProbeEnclosed

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

variable {a d m : I} {L : I → Prop} {p : I → Bool}

variable [Fintype I]

lemma left_end (z : DiskOrder P) (x : I) :
    ∃ i, P x i ∧ ∀ j, P i j → i ≤ j := by
  let X := Finset.univ.filter (P x)
  have u : X.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.eqv.refl x⟩⟩
  have v := (Finset.mem_filter.mp (X.min'_mem u)).2
  exact ⟨_,v,fun j t => X.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.eqv.trans v t⟩)⟩

/-- Among the blocks avoiding both endpoints, choose the one whose
    first occurrence is last. It can have no gap. -/
theorem last_start (z : DiskOrder P) (lo : ∀ w, a ≤ w) (hi : ∀ w, w ≤ d)
    (t : ∃ x, awayFrom P a d x) :
    ∃ i, awayFrom P a d i ∧ (∀ j, P i j → i ≤ j) ∧
      ∀ ⦃j k⦄, i < j → j < k → P i k → P i j := by
  let U := Finset.univ.filter fun i => awayFrom P a d i ∧ ∀ j, P i j → i ≤ j
  obtain ⟨x,m,n⟩ := t
  obtain ⟨q,e,g⟩ := left_end z x
  have h : U.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨fun k => m (z.eqv.trans e k),fun k => n (z.eqv.trans e k)⟩,g⟩⟩
  let i := U.max' h
  obtain ⟨u,v⟩ := (Finset.mem_filter.mp (U.max'_mem h)).2
  refine ⟨i,u,v,?_⟩
  intro j k l r p
  by_contra w
  obtain ⟨y,f,b⟩ := left_end z j
  have small {s} (t : P j s) := caught_inside z l r p w t
  have o : awayFrom P a d y := ⟨fun t => not_lt_of_ge (lo i)
    (small (z.eqv.trans f t)).1, fun t => not_lt_of_ge (hi k)
    (small (z.eqv.trans f t)).2⟩
  exact not_lt_of_ge (Finset.le_max' U y
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,o,b⟩)) (small f).1

end Frontier

end Xinghan.Plane
