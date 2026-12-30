import ProjectedRows

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {u : I → V} {b : I → Bool} {A : V → V → Prop}
variable {f : V → Hue} {T : Tables V} {H E : Finset (V × V)}

def followsRim (E : Finset (V × V)) (u : I → V) :=
  ∀ ⦃i j⦄, nextTo i j → viaEdges E (u i) (u j)

def bindsEnds (P : I → I → Prop) (i j : I) : Prop :=
  ∀ Q : I → I → Prop, DiskOrder Q → Resonates P Q →
    (∀ ⦃s t⦄, nextTo s t → bandSign P s = bandSign P t → Q s t) → Q i j

lemma binds_disk (a : DiskOrder P) (first : ∀ k, i ≤ k) (last : ∀ k, k ≤ j) :
    bindsEnds P i j := fun _ z h e => band_connection a z h e first last

variable [Fintype V]

theorem bound_slice (z : diskOrderOn E u) (e : followsRim E u)
    (a : bindsEnds P i j) (p : V → Bool) (m : diskMoment P u (rowsAt E p) ≠ 0) :
    sameChain E p (u i) (u j) := by
  have q : DiskOrder (pullDisk (sameChain E p) u) :=
    z _ (Finset.filter_subset _ _)
  obtain ⟨f,t,h⟩ := read_exists m
  have r := (Finset.mem_filter.mp t).2
  have d (i : I) : p (u i) = bandBit P i := by
    rw [← r]
    exact h i
  have w := moment_forces (rows_flip E p) m
  apply a _ q w
  intro k l v s
  exact connect_of_rel (edge_same.mpr ⟨e v,(d k).trans (((bit_iff _ _ _).mpr s).trans (d l).symm)⟩)

theorem linked_slice (z : diskOrderOn E u) (e : followsRim E u)
    (a : DiskOrder P) (p : V → Bool) (m : diskMoment P u (rowsAt E p) ≠ 0)
    (first : ∀ k, i ≤ k) (last : ∀ k, k ≤ j) :
    sameChain E p (u i) (u j) :=
  bound_slice z e (binds_disk a first last) p m

theorem disk_chain (z : diskOrderOn E u) (e : followsRim E u)
    (first : ∀ k, i ≤ k) (last : ∀ k, k ≤ j) (h : (validRows E).Nonempty) :
    ∃ f ∈ validRows E, sameChain E (firstMap f) (u i) (u j) := by
  obtain ⟨P,a,m⟩ := visible_disk z h
  obtain ⟨p,t⟩ := same_slice m
  have v := linked_slice z e a p t first last
  obtain ⟨f,s,_⟩ := read_exists t
  obtain ⟨r,w⟩ := Finset.mem_filter.mp s
  exact ⟨f,r,by rw [w]; exact v⟩

def linkedRows (E : Finset (V × V)) (a b : V) :=
  (validRows E).filter fun f => sameChain E (firstMap f) a b

/-- Only rows joining the ends remain after cancellation. -/
theorem moment_when_bound (z : diskOrderOn E u) (e : followsRim E u)
    (a : bindsEnds P i j) :
    diskMoment P u (validRows E) = diskMoment P u (linkedRows E (u i) (u j)) := by
  rw [diskMoment,diskMoment,linkedRows,Finset.sum_filter]
  rw [← Finset.sum_fiberwise _ firstMap,← Finset.sum_fiberwise (validRows E) firstMap
    (fun f => if sameChain E (firstMap f) (u i) (u j) then diskRead P u f else 0)]
  apply Finset.sum_congr rfl
  intro p _
  by_cases t : sameChain E p (u i) (u j)
  · apply Finset.sum_congr rfl
    intro f h
    exact (ite_eq_left (show sameChain E (firstMap f) (u i) (u j) from
      by rw [(Finset.mem_filter.mp h).2]; exact t)).symm
  · have q : diskMoment P u (rowsAt E p) = 0 :=
      Classical.byContradiction fun r => t (bound_slice z e a p r)
    trans (0 : ℤ)
    · exact q
    · symm
      apply Finset.sum_eq_zero
      intro f h
      rw [(Finset.mem_filter.mp h).2,ite_eq_right t]

theorem moment_on_linked (z : diskOrderOn E u) (e : followsRim E u)
    (a : DiskOrder P) (first : ∀ k, i ≤ k) (last : ∀ k, k ≤ j) :
    diskMoment P u (validRows E) = diskMoment P u (linkedRows E (u i) (u j)) :=
  moment_when_bound z e (binds_disk a first last)

end Xinghan.Plane
