import Fuse

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


/-- Enough darts in each fibre to account for every listed neighbour. -/
def friends (R : V → V → Prop) (S : Finset V) (x : V) := S.filter (R x)

lemma friend_mem {x y : V} {S : Finset V} :
    y ∈ friends R S x ↔ y ∈ S ∧ R x y := Finset.mem_filter

def CoversNames (R : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x y, R x y → x ∈ S ∧ y ∈ S

variable [Fintype D] {S : Finset V}

lemma count_bundles [DecidableEq V] (k : D → V) (S : Finset V) (r : ℕ)
    (many : ∀ x ∈ S, r ≤ (Finset.univ.filter fun i => k i = x).card) :
    r * S.card ≤ Fintype.card D := by
  have q := Finset.sum_le_sum (s := S) (f:=fun _ => r)
    (g:=fun x => (Finset.univ.filter fun i => k i = x).card) many
  rw [Finset.sum_const,smul_eq_mul,mul_comm,Finset.sum_card_fiberwise_eq_card_filter Finset.univ S k] at q
  exact q.trans (Finset.card_filter_le _ _)

theorem count_links (h : Drawing G k R) (r : ℕ)
    (many : ∀ x ∈ S, r ≤ (friends R S x).card) :
    r * S.card ≤ Fintype.card D := by
  apply count_bundles k
  intro x hx
  let B := Finset.univ.filter (fun i => k i = x)
  have sub : friends R S x ⊆ B.image (fun i => k (G.edge i)) := by
    intro y hy
    obtain ⟨i,hi,hj⟩ := h.edge x y (friend_mem.mp hy).2
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,hj⟩
  exact (many x hx).trans ((Finset.card_le_card sub).trans Finset.card_image_le)

theorem orbit_three (f : D → D) (hf : Injective f) (hn : ∀ x, f x ≠ x)
    (hs : ∀ x, f (f x) ≠ x) : 3 * fcard f Set.univ ≤ Fintype.card D := by
  let P := Parts (frel f)
  let _ : Fintype P := Fintype.ofFinite P
  have ec : (Finset.univ : Finset P).card = fcard f Set.univ :=
    (Finset.card_univ).trans (count_parts _)
  rw [←ec]
  apply count_bundles (block (frel f))
  intro p _
  obtain ⟨x,rfl⟩ := block_surj _ p
  let A : Finset D := {f (f x),f x,x}
  have size : A.card = 3 := by
    simp [A,hn,hs]
  have sym : ConnectSym (frel f) := fconnect_sym hf
  have a : block (frel f) (f x) = block (frel f) x :=
    ((block_eq sym _ _).mpr (fconnect1 f x)).symm
  have b : block (frel f) (f (f x)) = block (frel f) x :=
    ((block_eq sym _ _).mpr (fconnect1 f (f x))).symm.trans a
  rw [←size]
  apply Finset.card_le_card
  intro i hi
  simp only [A,Finset.mem_insert,Finset.mem_singleton] at hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rcases hi with rfl|rfl|rfl
  · exact b
  · exact a
  · exact rfl

end Xinghan.Plane
