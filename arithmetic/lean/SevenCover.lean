import Mathlib
namespace Xinghan.Cover
open Finset
open scoped Classical

variable {A : Type*} [DecidableEq A]

def Covers (E : A → A → Prop) (S C : Finset A) :=
  ∀ x ∈ S, ∀ y ∈ S, E x y → x ∈ C ∨ y ∈ C

noncomputable def nb (E : A → A → Prop) (S : Finset A) (x : A) :=
  S.filter fun y => E x y

theorem greedy (E : A → A → Prop) (hsym : ∀ x y, E x y → E y x)
    (hi : ∀ x, ¬ E x x) (p : A → ℚ) (S : Finset A)
    (hpay : ∀ T ⊆ S, ∀ x ∈ T, ((nb E T x).card:ℚ) ≤ (((nb E T x).card:ℚ)+1)*p x) :
    ∃ C ⊆ S, Covers E S C ∧ (C.card:ℚ) ≤ ∑ x ∈ S, p x := by
  induction S using Finset.strongInductionOn 
  case _ =>
    rename_i S ih
    by_cases hS : S.Nonempty
    · obtain ⟨a,ha,hmin⟩ := exists_min_image S (fun x => (nb E S x).card) hS
      let J := nb E S a
      let U := insert a J
      have haJ : a ∉ J := fun h => hi a (mem_filter.mp h).2
      have sub : U ⊆ S := insert_subset ha (filter_subset _ _)
      have haU : a ∈ U := mem_insert_self _ _
      have strict : S \ U ⊂ S := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h ha)).2 haU⟩
      obtain ⟨C,hC,hcover,hcost⟩ := ih _ strict
        (fun T h => hpay T (h.trans sdiff_subset))
      have bound : (J.card:ℚ) ≤ ∑ x ∈ U, p x := by
        have each (x : A) (hx : x ∈ U) : (J.card:ℚ) ≤ ((J.card:ℚ)+1)*p x := by
          have he := hpay S (Subset.refl _) x (sub hx)
          have hd : (J.card:ℚ) ≤ (nb E S x).card := by exact_mod_cast hmin x (sub hx)
          apply le_of_mul_le_mul_left _ (show 0 < ((nb E S x).card:ℚ)+1 by positivity)
          nlinarith only [mul_le_mul_of_nonneg_left he
            (by positivity : (0:ℚ) ≤ (J.card:ℚ)+1),hd]
        have hh := sum_le_sum each
        rw [sum_const,nsmul_eq_mul,← mul_sum, show U.card = J.card+1 from
          card_insert_of_notMem haJ, Nat.cast_add,Nat.cast_one] at hh
        exact le_of_mul_le_mul_left hh (by positivity)
      refine ⟨J ∪ C,union_subset (filter_subset _ _) (hC.trans sdiff_subset),?_,?_⟩
      · intro x hx y hy he
        by_cases xx : x ∈ J
        · exact .inl (mem_union_left _ xx)
        by_cases yy : y ∈ J
        · exact .inr (mem_union_left _ yy)
        have hx' : x ∈ S \ U := by
          apply mem_sdiff.mpr
          refine ⟨hx, fun h => ?_⟩
          rcases mem_insert.mp h with rfl | h
          · exact yy (mem_filter.mpr ⟨hy,he⟩)
          exact xx h
        have hy' : y ∈ S \ U := by
          apply mem_sdiff.mpr
          refine ⟨hy, fun h => ?_⟩
          rcases mem_insert.mp h with rfl | h
          · exact xx (mem_filter.mpr ⟨hx,hsym _ _ he⟩)
          exact yy h
        exact (hcover x hx' y hy' he).imp (mem_union_right _) (mem_union_right _)
      · have hle : ((J ∪ C).card:ℚ) ≤ (J.card:ℚ) + C.card := by exact_mod_cast card_union_le J C
        rw [← sum_sdiff sub]
        linarith
    · rw [not_nonempty_iff_eq_empty.mp hS]
      exact ⟨∅,by simp,by simp [Covers],by simp⟩

theorem scalar (d : ℕ) (x : ℚ) :
    (d:ℚ) ≤ ((d:ℚ)+1)*(4*x^2 + (d:ℚ)*(1-2*x)^2) := by
  nlinarith only [sq_nonneg (2*((d:ℚ)+1)*x-d)]

theorem split_cost (x y : ℚ) (hx : x ≤ 1/2) (hy : y ≤ 1/2) :
    (1-2*x)^2+(1-2*y)^2 ≤ 4*(1-x-y)^2 := by
  nlinarith [mul_nonneg (show 0 ≤ 1-2*x by linarith) (show 0 ≤ 1-2*y by linarith)]


noncomputable def edgeCost (E : A → A → Prop) (S : Finset A) (f : A → ℚ) :=
  ∑ x ∈ S, ∑ y ∈ nb E S x, (1-f x-f y)^2

theorem low (E : A → A → Prop) (hsym : ∀ x y, E x y → E y x)
    (hi : ∀ x, ¬ E x x) (f : A → ℚ) (S : Finset A) (hl : ∀ x ∈ S, f x ≤ 1/2) :
    ∃ C ⊆ S, Covers E S C ∧ (C.card:ℚ) ≤
       (∑ x ∈ S, 4*(f x)^2) + 2*edgeCost E S f := by
  let g (x : A) := (1-2*f x)^2
  let p (x : A) := 4*(f x)^2 + ∑ _ ∈ nb E S x, g x
  have hpay (T : Finset A) (ht : T ⊆ S) (x : A) (_ : x ∈ T) :
      ((nb E T x).card:ℚ) ≤ (((nb E T x).card:ℚ)+1)*p x := by
    have sub : nb E T x ⊆ nb E S x := filter_subset_filter _ ht
    have hd : ((nb E T x).card:ℚ) ≤ (nb E S x).card := Nat.cast_le.mpr (card_le_card sub)
    unfold p g
    rw [sum_const,nsmul_eq_mul]
    apply (scalar (nb E T x).card (f x)).trans
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hd (sq_nonneg _))) (by positivity)
  have swap : (∑ x ∈ S, ∑ y ∈ nb E S x, g y) = ∑ x ∈ S, ∑ _ ∈ nb E S x, g x := by
    simp only [nb, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases he : E x y
    · simp [he,hsym _ _ he]
    · have hy : ¬ E y x := fun h => he (hsym _ _ h)
      simp [he,hy]
  have sc : (∑ x ∈ S, ∑ y ∈ nb E S x, (g x + g y)) ≤ 4 * edgeCost E S f := by
    unfold edgeCost
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [mul_sum]
    exact sum_le_sum fun y hy => split_cost _ _ (hl x hx) (hl y (mem_filter.mp hy).1)
  simp only [sum_add_distrib] at sc
  rw [swap] at sc
  obtain ⟨C,hC,hg,hh⟩ := greedy E hsym hi p S hpay
  refine ⟨C,hC,hg,hh.trans ?_⟩
  unfold p
  rw [sum_add_distrib]
  linarith only [sc]

theorem cover_bound (E : A → A → Prop) (hsym : ∀ x y, E x y → E y x)
    (hi : ∀ x, ¬ E x x) (f : A → ℚ) (S : Finset A) :
    ∃ C ⊆ S, Covers E S C ∧ (C.card:ℚ) ≤
       (∑ x ∈ S, 4*(f x)^2) + 2*edgeCost E S f := by
  let T := S.filter (fun x => f x ≤ 1/2)
  have sub : T ⊆ S := filter_subset _ _
  obtain ⟨C,hC,hg,hh⟩ := low E hsym hi f T (fun x h => (mem_filter.mp h).2)
  refine ⟨(S \ T) ∪ C,union_subset sdiff_subset (hC.trans sub),?_,?_⟩
  · intro x hx y hy he
    by_cases xx : x ∈ T
    · by_cases yy : y ∈ T
      · exact (hg x xx y yy he).imp (mem_union_right _) (mem_union_right _)
      exact Or.inr (mem_union_left _ (mem_sdiff.mpr ⟨hy,yy⟩))
    exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨hx,xx⟩))
  · have hu : (((S \ T) ∪ C).card:ℚ) ≤ ((S \ T).card:ℚ) + C.card := by
      exact_mod_cast card_union_le (S \ T) C
    have hv : ((S \ T).card:ℚ) ≤ ∑ x ∈ S \ T, 4*(f x)^2 := by
      rw [← mul_one (((S \ T).card:ℚ)), ← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro x hx
      have h : ¬ f x ≤ 1/2 := fun e =>
        (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,e⟩)
      nlinarith
    have hmono : edgeCost E T f ≤ edgeCost E S f := by
      unfold edgeCost
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
      exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ sub) fun _ _ _ => sq_nonneg _
    rw [← sum_sdiff sub]
    linarith only [hu,hv,hmono,hh]

theorem seven (E : A → A → Prop) (hsym : ∀ x y, E x y → E y x)
    (hi : ∀ x, ¬ E x x) (f : A → ℚ) (S : Finset A)
    (h : (∑ x ∈ S, (f x)^2) + edgeCost E S f / 2 < 2) :
    ∃ C ⊆ S, Covers E S C ∧ C.card ≤ 7 := by
  obtain ⟨C,hC,hg,hh⟩ := cover_bound E hsym hi f S
  rw [← mul_sum] at hh
  have hlt : (C.card:ℚ) < 8 := by linarith
  exact ⟨C,hC,hg,Nat.le_of_lt_succ (by exact_mod_cast hlt : C.card < 8)⟩


theorem attained :
    let S : Finset (Fin 8) := univ
    let E := fun x y : Fin 8 => x ≠ y
    let f := fun _ : Fin 8 => (7/15:ℚ)
    ((∑ x ∈ S, (f x)^2) + edgeCost E S f / 2 = 28/15) ∧
    ∀ C ⊆ S, Covers E S C → 7 ≤ C.card := by
  intro S E f
  constructor
  · have hx (x : Fin 8) : nb E S x = S.erase x := by
      ext y
      simp [nb,E,S,ne_comm]
    have hh (x : Fin 8) : (nb E S x).card = 7 := by
      rw [hx,card_erase_of_mem (by simp [S])]
      simp [S]
    simp only [edgeCost,f,sum_const,nsmul_eq_mul,hh]
    norm_num [S]
  · intro C hs hc
    have h : (S \ C).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      by_contra hn
      exact (hc a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hn).elim
        (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2
    rw [card_sdiff_of_subset hs, show S.card = 8 by simp [S]] at h
    omega

end Xinghan.Cover
