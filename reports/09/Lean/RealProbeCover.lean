import HistoryLimit
import Mathlib.GroupTheory.Index

/-! Two finite-index branches. A common, fixed library of actual representatives
has optimal size max-index when the lookup can depend on the branch. If the
lookup happens before the branch is revealed, the intersection index is needed. -/
open Function
noncomputable section
namespace Eighth

private theorem surjection_of_le {X Y : Type} [Finite X] [Finite Y] [Nonempty Y]
    (h : Nat.card Y ≤ Nat.card X) : ∃ u : X → Y, Surjective u := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
  obtain ⟨g⟩ := Embedding.nonempty_of_card_le h
  exact ⟨invFun g,(leftInverse_invFun g.injective).surjective⟩

private theorem blocks_ordered {X C U V : Type} [Finite C] [Finite U] [Finite V]
    [Nonempty C] [Nonempty U] [Nonempty V] {K : ℕ} (f : X → C × U) (g : X → C × V)
    (cover : ∀ c u v, ∃ x, f x = (c,u) ∧ g x = (c,v))
    (h : Nat.card U ≤ Nat.card V) (hk : Nat.card (C × V) ≤ K) :
    ∃ a : Fin K → X, Surjective (f ∘ a) ∧ Surjective (g ∘ a) := by
  obtain ⟨r,hr⟩ := surjection_of_le h
  obtain ⟨b,hb⟩ := surjection_of_le
    (show Nat.card (C × V) ≤ Nat.card (Fin K) by rwa [Nat.card_fin])
  choose x hx hy using cover
  refine ⟨fun i => x (b i).1 (r (b i).2) (b i).2,?_,?_⟩
  · rintro ⟨c,u⟩
    obtain ⟨v,rfl⟩ := hr u
    obtain ⟨i,hi⟩ := hb (c,v)
    exact ⟨i,by simp only [comp_apply,hi,hx]⟩
  · rintro ⟨c,v⟩
    obtain ⟨i,hi⟩ := hb (c,v)
    exact ⟨i,by simp only [comp_apply,hi,hy]⟩

/-- A union of equal-size complete bipartite blocks admits a cover of optimal size. -/
theorem block_library {X C U V : Type} [Finite C] [Finite U] [Finite V]
    [Nonempty C] [Nonempty U] [Nonempty V] (K : ℕ) (f : X → C × U) (g : X → C × V)
    (cover : ∀ c u v, ∃ x, f x = (c,u) ∧ g x = (c,v)) :
    (∃ a : Fin K → X, Surjective (f ∘ a) ∧ Surjective (g ∘ a)) ↔
      max (Nat.card (C × U)) (Nat.card (C × V)) ≤ K := by
  constructor
  · rintro ⟨a,ha,hb⟩
    rw [← Nat.card_fin K]
    exact max_le (Nat.card_le_card_of_surjective _ ha) (Nat.card_le_card_of_surjective _ hb)
  · intro hk
    rcases le_total (Nat.card U) (Nat.card V) with h|h
    · exact blocks_ordered f g cover h (max_le_iff.mp hk).2
    · have cover' : ∀ c v u, ∃ x, g x = (c,v) ∧ f x = (c,u) := by
        intro c v u
        obtain ⟨a,ha⟩ := cover c u v
        exact ⟨a,ha.symm⟩
      obtain ⟨a,hg,hf⟩ := blocks_ordered g f cover' h (max_le_iff.mp hk).1
      exact ⟨a,hf,hg⟩

variable {G : Type} [AddCommGroup G] (A B : AddSubgroup G)

private theorem compatible (x y : G)
    (h : QuotientAddGroup.mk' (A ⊔ B) x = QuotientAddGroup.mk' (A ⊔ B) y) :
    ∃ z, QuotientAddGroup.mk' A z = QuotientAddGroup.mk' A x ∧
         QuotientAddGroup.mk' B z = QuotientAddGroup.mk' B y := by
  have hh : x - y ∈ A ⊔ B := QuotientAddGroup.eq_iff_sub_mem.mp h
  obtain ⟨a,ha,b,hb,he⟩ := AddSubgroup.mem_sup.mp hh
  refine ⟨x-a,QuotientAddGroup.eq_iff_sub_mem.mpr ?_,QuotientAddGroup.eq_iff_sub_mem.mpr ?_⟩
  · rw [show x-a-x = -a by abel]
    exact A.neg_mem ha
  · rw [show x-a-y = x-y-a by abel,← he,add_sub_cancel_left]
    exact hb

/-- Each branch may select its own index into a single list of actual corrections. -/
theorem shared_library [Finite (G ⧸ A)] [Finite (G ⧸ B)] (K : ℕ) :
    (∃ a : Fin K → G, Surjective (QuotientAddGroup.mk' A ∘ a) ∧
      Surjective (QuotientAddGroup.mk' B ∘ a)) ↔ max A.index B.index ≤ K := by
  let C := G ⧸ (A ⊔ B)
  let U := (A ⊔ B : AddSubgroup G) ⧸ A.addSubgroupOf (A ⊔ B)
  let V := (A ⊔ B : AddSubgroup G) ⧸ B.addSubgroupOf (A ⊔ B)
  let e : (G ⧸ A) ≃ C × U := AddSubgroup.quotientEquivProdOfLE le_sup_left
  let d : (G ⧸ B) ≃ C × V := AddSubgroup.quotientEquivProdOfLE le_sup_right
  let : Finite (C × U) := Finite.of_surjective e e.surjective
  let : Finite (C × V) := Finite.of_surjective d d.surjective
  let : Finite C := Finite.of_surjective (Prod.fst : C × U → C) (fun c => ⟨(c,0),rfl⟩)
  let : Finite U := Finite.of_surjective (Prod.snd : C × U → U) (fun u => ⟨(0,u),rfl⟩)
  let : Finite V := Finite.of_surjective (Prod.snd : C × V → V) (fun v => ⟨(0,v),rfl⟩)
  let f := QuotientAddGroup.mk' A
  let g := QuotientAddGroup.mk' B
  have hc : ∀ c u v, ∃ z, (e ∘ f) z = (c,u) ∧ (d ∘ g) z = (c,v) := by
    intro c u v
    obtain ⟨x,hx⟩ := (e.surjective.comp (QuotientAddGroup.mk'_surjective A)) (c,u)
    obtain ⟨y,hy⟩ := (d.surjective.comp (QuotientAddGroup.mk'_surjective B)) (c,v)
    have he : QuotientAddGroup.mk' (A ⊔ B) x = c := congrArg Prod.fst hx
    have hd : QuotientAddGroup.mk' (A ⊔ B) y = c := congrArg Prod.fst hy
    obtain ⟨z,hz,hz'⟩ := compatible A B x y (he.trans hd.symm)
    exact ⟨z,(congrArg e hz).trans hx,(congrArg d hz').trans hy⟩
  have h := block_library K (e ∘ f) (d ∘ g) hc
  simp only [Function.comp_assoc, Equiv.comp_surjective, ← Nat.card_congr e,
    ← Nat.card_congr d] at h
  exact h

/-- A single selection independent of the branch must hit every joint class. -/
theorem early_library [Finite (G ⧸ A)] [Finite (G ⧸ B)] (K : ℕ) :
    (∃ a : Fin K → G, ∀ x : G, ∃ i, x - a i ∈ A ∧ x - a i ∈ B) ↔
      (A ⊓ B).index ≤ K := by
  let q := QuotientAddGroup.mk' (A ⊓ B)
  have hfinite : (A ⊓ B).index ≠ 0 := AddSubgroup.index_inf_ne_zero
    (show A.index ≠ 0 from (Nat.card_pos (α := G ⧸ A)).ne')
    (show B.index ≠ 0 from (Nat.card_pos (α := G ⧸ B)).ne')
  let : Finite (G ⧸ (A ⊓ B)) := Nat.finite_of_card_ne_zero hfinite
  constructor
  · rintro ⟨a,ha⟩
    have hs : Surjective (q ∘ a) := by
      intro c
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (A ⊓ B) c
      obtain ⟨i,hi⟩ := ha x
      exact ⟨i,(QuotientAddGroup.eq_iff_sub_mem.mpr hi).symm⟩
    rw [AddSubgroup.index_eq_card,← Nat.card_fin K]
    exact Nat.card_le_card_of_surjective _ hs
  · intro hk
    obtain ⟨b,hb⟩ := surjection_of_le
      (show Nat.card (G ⧸ (A ⊓ B)) ≤ Nat.card (Fin K) by rw [Nat.card_fin]; exact hk)
    obtain ⟨s,hs⟩ := (QuotientAddGroup.mk'_surjective (A ⊓ B)).hasRightInverse
    refine ⟨s ∘ b,fun x => ?_⟩
    obtain ⟨i,hi⟩ := hb (q x)
    exact ⟨i,QuotientAddGroup.eq_iff_sub_mem.mp ((hs (b i)).trans hi).symm⟩

theorem joint_index : (A ⊓ B).index * (A ⊔ B).index = A.index * B.index := by
  rw [AddSubgroup.index_inf, mul_right_comm,
    ← AddSubgroup.relIndex_sup_left B A, AddSubgroup.relIndex_mul_index le_sup_left]

end Eighth
