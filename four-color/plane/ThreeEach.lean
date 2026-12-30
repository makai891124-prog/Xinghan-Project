import Oblong

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {U W : Finset V}

def completeBipartite (U W : Finset V) (i j : V) :=
  (i ∈ U ∧ j ∈ W) ∨ (i ∈ W ∧ j ∈ U)

lemma bipartite_free (dis : ∀ i ∈ U, i ∈ W → False) :
    NoTriple (completeBipartite U W) := by
  intro i j k a b c
  rcases a with a|a <;> rcases b with b|b
  · exact dis j b.1 a.2
  · exact c.elim (fun t => dis i a.1 t.2) (fun t => dis k b.2 t.1)
  · exact c.elim (fun t => dis k t.1 b.2) (fun t => dis i t.2 a.1)
  · exact dis j a.2 b.1

theorem exclude_bipartite (hr : Neighbours R) (hp : Drawn R)
    (hu : U.card = 3) (hw : W.card = 3)
    (through : ∀ i ∈ U, ∀ j ∈ W, R i j) : False := by
  let L := completeBipartite U W
  have sub : ∀ i j, L i j → R i j := by
    rintro i j (⟨a,b⟩|⟨a,b⟩)
    · exact through _ a _ b
    · exact hr.back _ _ (through _ b _ a)
  have simple : Neighbours L := by
    refine ⟨?_,fun i j e => hr.diff _ _ (sub _ _ e)⟩
    rintro i j (⟨a,b⟩|⟨a,b⟩)
    · exact Or.inr ⟨b,a⟩
    · exact Or.inl ⟨b,a⟩
  have sup : CoversNames L (U ∪ W) := by
    rintro i j (⟨a,b⟩|⟨a,b⟩)
    · exact ⟨Finset.mem_union_left W a,Finset.mem_union_right U b⟩
    · exact ⟨Finset.mem_union_right U a,Finset.mem_union_left W b⟩
  have deg (i : V) (hi : i ∈ U ∪ W) : 3 ≤ (friends L (U ∪ W) i).card := by
    rcases Finset.mem_union.mp hi with a|a
    · rw [←hw]
      exact Finset.card_le_card (fun j hj => friend_mem.mpr
        ⟨Finset.mem_union_right U hj,Or.inl ⟨a,hj⟩⟩)
    · rw [←hu]
      exact Finset.card_le_card (fun j hj => friend_mem.mpr
        ⟨Finset.mem_union_left W hj,Or.inr ⟨a,hj⟩⟩)
  have tf : NoTriple L := bipartite_free (fun i a b => hr.diff i i (through _ a _ b) rfl)
  have pos : (U ∪ W).Nonempty := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    exact ⟨x,Finset.mem_union_left _ hx⟩
  have top := triangle_free_budget simple (fewer_edges hp sub) sup pos tf deg
  have tiny := Finset.card_union_le U W
  omega

end Xinghan.Plane
