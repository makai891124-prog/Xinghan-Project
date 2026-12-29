import FifteenRecallKnown

/-!
对任意已经足够的编码，挑出两两能被未来区别的样本作为下界。这里直接界定可用名字数，未限定名字必须以二的幂分配。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}

abbrev History := List Bool

def Adequate (domain : History → Prop) (equivObs : History → History → Prop)
    (size : Nat) (f : History → Nat) :=
  (∀ w, domain w → f w < size) ∧
  (∀ w v, domain w → domain v → f w=f v → equivObs w v)

def Optimum (domain : History → Prop) (equivObs : History → History → Prop)
    (size : Nat) (f : History → Nat) :=
  Adequate domain equivObs size f ∧
    ∀ k g, Adequate domain equivObs k g → size≤k

theorem cardinal (f : Nat → Nat) (r : ∀ i < k, f i < n)
    (m : ∀ i < k, ∀ j < k, f i=f j → i=j) : k≤n := by
  have aux (s : List Nat) (a : s.Nodup) (h : ∀ i ∈ s, i<k) : (s.map f).Nodup := by
    induction s with
    | nil => simp
    | cons i s ih =>
      obtain ⟨u,v⟩ := List.nodup_cons.mp a
      have l : ∀ j ∈ s, j<k := fun _ t => h _ (List.mem_cons_of_mem _ t)
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih v l⟩
      intro t
      obtain ⟨j,hj,e⟩ := List.mem_map.mp t
      exact u ((m j (l _ hj) i (h _ List.mem_cons_self) e) ▸ hj)
  have z : (List.range k).map f ⊆ List.range n := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (r i (List.mem_range.mp hi))
  simpa using (aux _ List.nodup_range (fun _ t => List.mem_range.mp t)).length_le_of_subset z

theorem optimal {D : History → Prop} {R : History → History → Prop}
    {f : History → Nat} (ok : ∀ w, D w → f w<k)
    (eq : ∀ w v, D w → D v → (R w v ↔ f w=f v))
    (x : Nat → History) (all : ∀ i<k, D (x i) ∧ f (x i)=i) :
    Optimum D R k f := by
  refine ⟨⟨ok,fun w v a b => (eq w v a b).mpr⟩,?_⟩
  intro l g t
  apply cardinal (fun i => g (x i)) (fun i h => t.1 _ (all _ h).1)
  intro i hi j hj e
  obtain ⟨a,b⟩ := all i hi
  obtain ⟨u,v⟩ := all j hj
  exact b.symm.trans (((eq _ _ a u).mp (t.2 _ _ a u e)).trans v)

def lengthIs (k : Nat) (w : History) := w.length=k

theorem known (o : n%2=1) (k : Nat) :
    Optimum (lengthIs k) (Same n) (limit n k) (small n) := by
  refine optimal ?_ ?_ (atTime k) (fun _ h => exact_example h)
  · intro w a
    exact (show w.length=k from a) ▸ inside (by omega : 0<n) w
  intro w v a b
  exact reduced o ((show w.length=k from a).trans (show v.length=k from b).symm)

end Xinghan.Marked.Recall
