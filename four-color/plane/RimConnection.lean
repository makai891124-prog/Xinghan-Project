import ArcSize

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {u : I → V} {b : I → Bool} {A : V → V → Prop}
variable {f : V → Hue} {T : Tables V} {H E : Finset (V × V)}

/-- A finite boundary walk with the disjoint-path exclusion at every
    increasing quadruple of positions. Repeated labels are allowed. -/
structure RimArc (R : V → V → Prop) (u : I → V) : Prop where
  edge : ∀ ⦃i j⦄, nextTo i j → Kempe.Adj R (u i) (u j)
  split : ∀ ⦃i j k l⦄, i < j → j < k → k < l → Kempe.Noncrossing R (u i) (u j) (u k) (u l)

variable {v w : V}

lemma edge_walk (h : ∀ ⦃i j⦄, viaEdges H i j → Kempe.Adj R i j)
    (t : connect (viaEdges H) v w) :
    Kempe.Walk R (connect (viaEdges H) v) v w := by
  induction t with
  | refl => exact .start (connect_refl _)
  | tail p e ih => exact ih.step (h e) (connect_trans p (connect_of_rel e))

omit [Fintype I] in
lemma arc_flat (z : RimArc R u) (h : ∀ ⦃i j⦄, viaEdges H i j → Kempe.Adj R i j) :
    DiskOrder (edgeDisk u H) := by
  have q : Equivalence (connect (viaEdges H)) := symmetric_parts (fun _ _ t => t.symm)
  refine ⟨⟨fun _ => q.refl _,fun t => q.symm t,fun t d => q.trans t d⟩,?_⟩
  intro i j k l a b c p s
  by_contra bad
  exact z.split a b c ⟨_,_,edge_walk h p,edge_walk h s,
    fun _ m n => bad (q.trans m (q.symm n))⟩

lemma pair_link (h : ∀ ⦃i j⦄, viaEdges E i j → Kempe.Adj R i j)
    (t : sameChain E (firstMap f) v w) :
    Kempe.Link R f ((f v).1,false) ((f v).1,true) v w := by
  have live (x : V) (m : sameChain E (firstMap f) v x) :
      Kempe.Two f ((f v).1,false) ((f v).1,true) x := by
    have e : (f v).1 = (f x).1 := chain_value (p:=firstMap f) m
    rw [e]
    unfold Kempe.Two
    cases f x with
    | mk a b => cases b <;> simp
  induction t with
  | refl => exact .start (live _ (connect_refl _))
  | tail p e ih => exact ih.step (h (edge_same.mp e).1) (live _ (connect_trans p (connect_of_rel e)))

variable [Fintype V]

def allEdges (R : V → V → Prop) :=
  (Finset.univ : Finset (V × V)).filter (fun t => R t.1 t.2)

lemma via_all : viaEdges (allEdges R) v w ↔ Kempe.Adj R v w := by
  simp [viaEdges,allEdges,Kempe.Adj]

omit [Fintype I] in
lemma rim_disk (z : RimArc R u) : diskOrderOn (allEdges R) u := by
  intro H t
  apply arc_flat z
  intro i j h
  exact via_all.mp (h.imp (fun e => t e) (fun e => t e))

lemma rim_rows : f ∈ validRows (allEdges R) ↔ Kempe.Proper R f := by
  simp only [validRows,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · exact fun h i j e => h (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  · exact fun h _ e => h (Finset.mem_filter.mp e).2

theorem rim_connection (z : RimArc R u) (first : ∀ k, i ≤ k) (last : ∀ k, k ≤ j)
    (given : ∃ f, Kempe.Proper R f) :
    ∃ f, Kempe.Proper R f ∧ Kempe.Link R f ((f (u i)).1,false) ((f (u i)).1,true) (u i) (u j) := by
  obtain ⟨g,m⟩ := given
  obtain ⟨f,t,q⟩ := disk_chain (rim_disk z) (fun _ _ a => via_all.mpr (z.edge a))
    first last ⟨g,rim_rows.mpr m⟩
  exact ⟨f,rim_rows.mp t,pair_link (fun _ _ e => via_all.mp e) q⟩

end Xinghan.Plane
