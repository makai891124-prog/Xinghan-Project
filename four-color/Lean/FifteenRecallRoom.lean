import FifteenRecallHorizon

/-!
把有限可见的所有余数连续编号。构造每个名字的样本，遗漏若非空只需要任选一例。这个下界允许任意替代编码。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}

theorem rank_fits {s : List Nat} (h : s.Sublist (List.range k)) (a : i<k) :
    s.idxOf i < min k (s.length+1) := by
  have l := h.length_le
  rw [List.length_range] at l
  have m := List.idxOf_le_length (l:=s) (a:=i)
  by_cases p : s.length=k
  · have e := h.eq_of_length (by rwa [List.length_range])
    have b : i ∈ s := by rw [e];exact List.mem_range.mpr a
    have t := List.idxOf_lt_length_iff.mpr b
    omega
  omega

theorem rank_all {s : List Nat} (h : s.Sublist (List.range k)) :
    ∃ f : Nat → Nat, ∀ i<min k (s.length+1), f i<k ∧ s.idxOf (f i)=i := by
  have e : ∃ j, s.length<k → j<k ∧ j∉s := by
    by_cases b : s.length<k
    · apply Classical.byContradiction
      intro t
      have c : List.range k ⊆ s := by
        intro y hy
        exact Classical.byContradiction fun u => t ⟨y,fun _ => ⟨List.mem_range.mp hy,u⟩⟩
      have m := List.nodup_range.length_le_of_subset c
      rw [List.length_range] at m
      omega
    exact ⟨0,fun t => False.elim (b t)⟩
  obtain ⟨j,ej⟩ := e
  refine ⟨fun i => if p : i<s.length then s[i] else j,?_⟩
  intro i a
  dsimp only
  by_cases b : i<s.length
  · rw [dite_eq_left b]
    exact ⟨List.mem_range.mp (h.subset (List.getElem_mem b)),
      (List.nodup_range.sublist h).idxOf_getElem i b⟩
  rw [dite_eq_right b]
  obtain ⟨c,d⟩ := ej (by omega)
  have u := mt List.idxOf_lt_length_iff.mp d
  have v := List.idxOf_le_length (l:=s) (a:=j)
  exact ⟨c,by omega⟩

theorem local_memory (h : 3≤n) (o : n%2=1) (x : Fin n)
    (z : Xinghan.Boundary.Color) (k l : Nat) :
    Optimum (lengthIs k) (TogetherOn x z k l) (needed n k l) (projected n k l) := by
  have e : (room n k l).Sublist (List.range (limit n k)) := List.filter_sublist
  obtain ⟨f,hf⟩ := rank_all e
  refine optimal ?_ ?_ (fun i => atTime k (f i)) ?_
  · intro w a
    exact rank_fits e (fits (by omega : 0<n) a)
  · intro w v a b
    exact (fixed h x z a b).trans (quotient h o a b)
  intro i a
  obtain ⟨b,c⟩ := hf i a
  obtain ⟨d,t⟩ := exact_example b
  exact ⟨d,by rw [projected,t,c]⟩

end Xinghan.Marked.Recall
