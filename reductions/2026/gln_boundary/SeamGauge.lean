import SeamFree

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

/-!
Maximise the marked support within one reading. At a vertex touching
an unmarked edge, the three exponents must then be pairwise distinct.
In particular no two unmarked edges meet. This normalisation does not
minimise the *number of dots*. -/

open Classical
variable {m : ℕ}

def edgeName (q : Fin 0 ⊕ Fin m × Bool) : Fin m := Sum.elim Fin.elim0 Prod.fst q

namespace Side

def edgeAt (s : Side 0 m) (v : Fin s.vertices) (i : D) : Fin m :=
  edgeName (s.incidence (v,i))

lemma closed_slots (s : Side 0 m) (x : Word m) (v : Fin s.vertices) (i : D) :
    s.atSlot (fun _ => 0) x v i = x (s.edgeAt v i) := by
  unfold atSlot edgeAt
  cases s.incidence (v,i) with
  | inl j => exact Fin.elim0 j
  | inr => rfl

def Clean (s : Side 0 m) (a : Word m) : Prop :=
  ∀ v i, a (s.edgeAt v i) = 0 → Function.Injective (fun j => a (s.edgeAt v j))

def gauge (s : Side 0 m) (v : Fin s.vertices) (t : D) (a : Word m) : Word m :=
  fun e => if e ∈ Set.range (s.edgeAt v) then a e + t else a e

lemma gauge_at (s : Side 0 m) (v : Fin s.vertices) (t : D) (a : Word m) (i : D) :
    s.gauge v t a (s.edgeAt v i) = a (s.edgeAt v i) + t := by
  rw [gauge,ite_eq_left (Set.mem_range_self i)]

def active (a : Word m) : Finset (Fin m) := Finset.univ.filter fun e => a e ≠ 0

lemma enlarge (s : Side 0 m) (a : Word m) (h : ¬s.Clean a) :
    ∃ v t, active a ⊂ active (s.gauge v t a) := by
  unfold Clean at h
  simp only [not_forall] at h
  obtain ⟨v,i,hz,hbad⟩ := h
  have hn : ¬Function.Surjective (fun j => a (s.edgeAt v j)) :=
    fun hs => hbad (Finite.injective_iff_surjective.mpr hs)
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨r,hr⟩ := hn
  have he (j : D) : s.gauge v (-r) a (s.edgeAt v j) ≠ 0 := by
    rw [gauge_at,← sub_eq_add_neg,ne_eq,sub_eq_zero]
    exact hr j
  refine ⟨v,-r,?_,?_⟩
  · intro e ha
    rcases Classical.em (e ∈ Set.range (s.edgeAt v)) with ⟨j,rfl⟩|he'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he j⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [gauge,ite_eq_right he']; exact (Finset.mem_filter.mp ha).2⟩
  · intro le
    exact (Finset.mem_filter.mp (le (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he i⟩))).2 hz

end Side

namespace Palette
variable {K : Type} [Field K] (p : Palette K)

lemma product_star (s : Side 0 m) {x : Word m} (h : s.Proper (fun _ => 0) x)
    (v : Fin s.vertices) : ∏ i, p.c (x (s.edgeAt v i)) = 1 := by
  have he := (p.vertex_iff _).mpr (h v)
  simp only [s.closed_slots,Fin.sum_univ_three] at he
  have ht := (p.add_zero_iff _ _).mp he
  have hn : p.c (x (s.edgeAt v 0)) + p.c (x (s.edgeAt v 1)) ≠ 0 :=
    ht.symm ▸ p.nz _
  rw [Fin.prod_univ_three,← ht,mul_assoc,p.vertex_product hn]

lemma gauge_mark (s : Side 0 m) {x : Word m} (h : s.Proper (fun _ => 0) x)
    (a : Word m) (v : Fin s.vertices) (t : D) :
    p.mark (s.gauge v t a) x = p.mark a x := by
  have hi : Function.Injective (s.edgeAt v) := by
    intro i j e
    apply h v
    rw [s.closed_slots,s.closed_slots,e]
  have he (e : Fin m) : p.c (x e) ^ (s.gauge v t a e).val =
      p.c (x e) ^ (a e).val *
        (if e ∈ Finset.univ.image (s.edgeAt v) then p.c (x e) ^ t.val else 1) := by
    have hh : e ∈ Finset.univ.image (s.edgeAt v) ↔ e ∈ Set.range (s.edgeAt v) := by
      simp [Set.mem_range]
    by_cases hm : e ∈ Set.range (s.edgeAt v)
    · rw [Side.gauge,ite_eq_left hm,ite_eq_left (hh.mpr hm),Fin.val_add,p.power_reduce,pow_add]
    · rw [Side.gauge,ite_eq_right hm,ite_eq_right (mt hh.mp hm),mul_one]
  simp only [mark,he,Finset.prod_mul_distrib]
  rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.prod_image hi.injOn,Finset.prod_pow,p.product_star s h,one_pow,mul_one]

theorem gauge_response (s : Side 0 m) (a : Word m) (v : Fin s.vertices) (t : D) :
    p.response s (s.gauge v t a) = p.response s a := by
  funext x
  rw [Subsingleton.elim x (fun _ => 0)]
  apply Finset.sum_congr rfl
  intro y _
  split
  next h => exact p.gauge_mark s h a v t
  next => rfl

theorem clean_rep (s : Side 0 m) (a : Word m) :
    ∃ b, s.Clean b ∧ p.response s b = p.response s a ∧ Side.active a ⊆ Side.active b := by
  let f := Finset.univ.filter (fun b => p.response s b = p.response s a ∧
      Side.active a ⊆ Side.active b)
  have ha : a ∈ f := by simp [f]
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image f (fun b => (Side.active b).card) ⟨a,ha⟩
  have he := (Finset.mem_filter.mp hb).2
  refine ⟨b,?_,he⟩
  by_contra hn
  obtain ⟨v,t,hlt⟩ := s.enlarge b hn
  have hh : s.gauge v t b ∈ f := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (p.gauge_response s b v t).trans he.1,he.2.trans hlt.1⟩
  exact (Finset.card_lt_card hlt).not_ge (hmax _ hh)

end Palette
end Xinghan.Boundary
