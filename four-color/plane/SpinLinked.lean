import SpinFront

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

variable [Fintype I]

theorem missing_link (z : Batch false (sameChain E p) u (live I) T)
    (m : ∀ f ∈ T, firstMap f = p) (e : followsRim E u)
    (first : ∀ k, i ≤ k) (last : ∀ k, k ≤ j)
    (d : ¬ sameChain E p (u i) (u j)) : (∑ f ∈ T, weight (f ∘ u)) = 0 := by
  let P := pullDisk (sameChain E p) u
  have start (k : I) (g : whole P (· < k)) (w : p (u k) = true) :
      (∑ f ∈ T, weight (f ∘ u)) = 0 := by
    apply lost_before z g
    intro f s
    rw [←m f s] at w
    exact w
  have q : DiskOrder P := z.disk
  by_cases v : p (u i) = true
  · exact start i (fun _ _ _ y => (not_lt_of_ge (first _) y).elim) v
  obtain ⟨l,r,endp⟩ := end_of_first q i
  rcases (last l).eq_or_lt with a|a
  · exact (d (show P i j from a ▸ r)).elim
  obtain ⟨k,t⟩ := next_exists a
  have no : ¬shuts P i := fun ⟨w,m,_⟩ => not_lt_of_ge (first w) m
  have out := outer_whole q (q.eqv.symm r) endp no
  have sep : whole P (· < k) := by
    intro g b f b₁
    have y : g ≤ l := le_of_not_gt fun h => not_lt_of_ge (t.2 g h) b₁
    exact lt_of_le_of_lt (out f ⟨y,not_lt_of_ge (first g)⟩).1 t.1
  apply start k sep
  have h : p (u l) ≠ p (u k) := by
    intro equal
    exact endp ⟨k,t.1,connect_of_rel (edge_same.mpr ⟨e t,equal⟩)⟩
  have c : p (u i) = p (u l) := chain_value (show sameChain E p (u i) (u l) from r)
  rw [← c] at h
  exact (show ∀ a b : Bool, a ≠ true → a ≠ b → b = true by decide) _ _ v h

def sees (E : Finset (V × V)) (u : I → V) (i j : I) (f : V → Hue) :=
  sameChain E (firstMap f) (u i) (u j)

variable [Fintype V]

theorem only_linked (z : diskOrderOn E u) (m : Flexible E T) (e : followsRim E u)
    (first : ∀ k, i ≤ k) (last : ∀ k, k ≤ j) :
    (∑ f ∈ T.filter (sees E u i j), weight (f ∘ u)) = (T.card : ℚ) := by
  rw [Finset.sum_filter,← sum_weight z m,
    ← Finset.sum_fiberwise T firstMap,
    ← Finset.sum_fiberwise T firstMap (fun f => weight (f ∘ u))]
  apply Finset.sum_congr rfl
  intro p _
  by_cases r : sameChain E p (u i) (u j)
  · apply Finset.sum_congr rfl
    intro f h
    rw [sees,(Finset.mem_filter.mp h).2,ite_eq_left r]
  have a := by_lane z m false p
  have sub : subtable false T p = T.filter (fun f => firstMap f = p) := by
    ext
    simp only [subtable,Finset.mem_filter]
    rfl
  rw [sub] at a
  have q := missing_link a
    (fun _ h => (Finset.mem_filter.mp h).2) e first last r
  refine Eq.trans ?_ q.symm
  apply Finset.sum_eq_zero
  intro f h
  rw [sees,(Finset.mem_filter.mp h).2,ite_eq_right r]

end Spin

end Xinghan.Plane
