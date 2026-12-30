import Threads

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S : Finset V} {P : V → Prop} {a c : V}

def insideEdge (R : V → V → Prop) (P : V → Prop) (i j : V) := R i j ∧ P i ∧ P j

lemma along_back (hr : Neighbours R) {u v : V} (h : connect (insideEdge R P) u v) :
    connect (insideEdge R P) v u := by
  induction h with
  | refl => exact connect_refl _
  | tail _ e ih =>
    exact connect_trans (connect_of_rel ⟨hr.back _ _ e.1,e.2.2,e.2.1⟩) ih

lemma along_more {L : V → V → Prop} {Q : V → Prop}
    (e : ∀ i j, P i → P j → R i j → L i j) (f : ∀ i, P i → Q i) :
    connect (insideEdge R P) a c → connect (insideEdge L Q) a c :=
  connect_mono (fun _ _ h => ⟨e _ _ h.2.1 h.2.2 h.1,f _ h.2.1,f _ h.2.2⟩)

lemma gather_keep (x : V) (hx : x ∈ S) (hs : CoversNames R S) (U : Finset V) :
    CoversNames (quotientAdj R (gather x U)) S := by
  have stay (i : V) (hi : i ∈ S) : gather x U i ∈ S := by
    unfold gather
    split
    · exact hx
    · exact hi
  rintro _ _ ⟨_,i,j,e,rfl,rfl⟩
  exact ⟨stay i (hs _ _ e).1,stay j (hs _ _ e).2⟩

/-- Shrink the component of a inside P with c withheld. Every neighbour
    of a in P other than c goes to a, even off the chosen path. -/
theorem shrink_path (hr : Neighbours R) (hg : Drawn R) (hs : CoversNames R S)
    (ha : a ∈ S) (ne : a ≠ c) (pa : P a) (h : connect (insideEdge R P) a c) :
    ∃ m : V → V, Drawn (quotientAdj R m) ∧ CoversNames (quotientAdj R m) S ∧
      m a = a ∧ m c = c ∧ (∀ i, ¬P i → m i = i) ∧
      (∀ i, R a i → P i → i ≠ c → m i = a) ∧ quotientAdj R m a c := by
  let K := insert c (S.filter (fun j => ¬P j))
  have nk (j : V) (pj : P j) (nj : j ≠ c) : j ∉ K := fun q =>
    (Finset.mem_filter.mp ((Finset.mem_insert.mp q).resolve_left nj)).2 pj
  obtain ⟨U,hu,ou,hw,ex⟩ := gather_component hr hg hs ha (nk a pa ne)
  have free (i : V) (hi : i ∈ K) : i ∉ U := fun q => (Finset.mem_sdiff.mp (ou q)).2 hi
  have nc : c ∉ U := free _ (Finset.mem_insert_self _ _)
  have go {i j : V} (hi : i ∈ U) (e : R i j) (pj : P j) (nj : j ≠ c) : j ∈ U := by
    by_contra miss
    exact nk _ pj nj (ex _ hi _ miss e)
  have enter {j : V} (q : connect (insideEdge R P) a j) :
      j ∈ U ∨ ∃ i ∈ U, R i c := by
    induction q with
    | refl => exact Or.inl hu
    | @tail i j _ e ih =>
      rcases ih with hi|stop
      · by_cases nj : j = c
        · exact Or.inr ⟨i,hi,nj ▸ e.1⟩
        exact Or.inl (go hi e.1 e.2.2 nj)
      · exact Or.inr stop
  obtain ⟨i,hi,e⟩ := (enter h).resolve_left nc
  refine ⟨_,hw,gather_keep a ha hs U,here_gather _ _ hu,away_gather _ _ nc,?_,
    fun _ r p n => here_gather _ _ (go hu r p n),
    ne,i,c,e,here_gather _ _ hi,away_gather _ _ nc⟩
  intro j np
  apply away_gather
  intro hj
  obtain ⟨js,n⟩ := Finset.mem_sdiff.mp (ou hj)
  exact n (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨js,np⟩))

end Xinghan.Plane
