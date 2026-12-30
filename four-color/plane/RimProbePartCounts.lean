import RimProbeCornerFace

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R Q : V → V → Prop} {x i j : D}

variable {A B : Type} {L : A → A → Prop} {M : B → B → Prop} {p : A → B}

lemma parts_push (l : ConnectSym L) (m : ConnectSym M)
    (f : ∀ i j, connect L i j → connect M (p i) (p j))
    (s : ∀ j, ∃ i, connect M (p i) j) :
    ∃ g : Parts L → Parts M, Surjective g ∧ ∀ i, g (block L i) = block M (p i) := by
  let q := surjInv (block_surj L)
  let g := fun v => block M (p (q v))
  have e (i) : g (block L i) = block M (p i) :=
    (block_eq m _ _).mpr (f _ _ ((block_eq l _ _).mp (surjInv_eq (block_surj L) _)))
  refine ⟨g,?_,e⟩
  intro v
  obtain ⟨j,rfl⟩ := block_surj M v
  obtain ⟨i,h⟩ := s j
  exact ⟨_,(e i).trans ((block_eq m _ _).mpr h)⟩

variable [Fintype A] [Fintype B]

lemma parts_le (l : ConnectSym L) (m : ConnectSym M)
    (f : ∀ i j, connect L i j → connect M (p i) (p j))
    (s : ∀ j, ∃ i, connect M (p i) j) :
    nComp M Set.univ ≤ nComp L Set.univ := by
  let _ : Fintype (Parts L) := Fintype.ofFinite _
  let _ : Fintype (Parts M) := Fintype.ofFinite _
  obtain ⟨g,r,_⟩ := parts_push l m f s
  rw [←count_parts M,←count_parts L]
  exact Fintype.card_le_of_surjective g r

lemma parts_more (l : ConnectSym L) (m : ConnectSym M)
    (f : ∀ i j, connect L i j → connect M (p i) (p j))
    (s : ∀ j, ∃ i, connect M (p i) j) {u v : A}
    (a : connect M (p u) (p v)) (b : ¬ connect L u v) :
    nComp M Set.univ < nComp L Set.univ := by
  let _ : Fintype (Parts L) := Fintype.ofFinite _
  let _ : Fintype (Parts M) := Fintype.ofFinite _
  obtain ⟨g,r,e⟩ := parts_push l m f s
  rw [←count_parts M,←count_parts L]
  apply Fintype.card_lt_of_surjective_not_injective g r
  intro t
  exact b ((block_eq l _ _).mp (t ((e u).trans
    (((block_eq m _ _).mpr a).trans (e v).symm))))

end Frontier

end Xinghan.Plane
