import SpinMoves

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

variable {I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {a b : Bool} {J : I → Prop} {w : I → Hue}

variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T U : Tables V} {f : V → Hue} {p : V → Bool} {t : List I}

variable [Fintype I] [Fintype V]

theorem linked_in (z : diskOrderOn E u) (m : Flexible E T) (e : followsRim E u)
    (first : ∀ k, i ≤ k) (last : ∀ k, k ≤ j) (a : T.Nonempty) :
    ∃ f ∈ T, sameChain E (firstMap f) (u i) (u j) ∧ weight (f ∘ u) ≠ 0 := by
  have t := only_linked z m e first last
  have n : (T.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr a).ne'
  obtain ⟨f,h,q⟩ := Finset.exists_ne_zero_of_sum_ne_zero (t.symm ▸ n :
    (∑ f ∈ T.filter (sees E u i j), weight (f ∘ u)) ≠ 0)
  obtain ⟨v,b⟩ := Finset.mem_filter.mp h
  exact ⟨f,v,b,q⟩

/-- A prescribed input colouring is enough. Each step flips one connected
    component, interchanging colours that differ in a single bit. -/
theorem from_given (z : RimArc R u) (first : ∀ k, i ≤ k) (last : ∀ k, k ≤ j)
    (ok : Kempe.Proper R f) :
    ∃ g, connect (swapStep R) f g ∧ Kempe.Proper R g ∧
      Kempe.Link R g (false,false) (false,true) (u i) (u j) := by
  have m : f ∈ orbitFrom R f := Finset.mem_filter.mpr ⟨Finset.mem_univ _,connect_refl _⟩
  obtain ⟨g,a,h,t⟩ := linked_in (rim_disk z) (orbit_flexible R f)
    (fun _ _ y => via_all.mpr (z.edge y)) first last ⟨f,m⟩
  have d : connect (swapStep R) f g := (Finset.mem_filter.mp a).2
  have r : (g (u i)).1 = false := by
    by_contra b
    have k : ((g ∘ u) i).1 = true := Bool.eq_true_of_not_eq_false b
    exact t (start_zero k (traceList I) (Finset.sortedLT_sort _).pairwise
      (by simp [traceList]) (live I) trivial (fun _ e => (not_lt_of_ge (first _) e).elim) (unitAt 0))
  have q := pair_link (fun _ _ e => via_all.mp e) h
  rw [r] at q
  exact ⟨g,d,keeps_proper d ok,q⟩

end Spin

end Xinghan.Plane
