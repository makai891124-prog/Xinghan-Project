import Operational

namespace Xinghan.Branch
open Finset
open scoped Classical

variable {H A B C : Type} [Fintype H] [Nonempty H]

noncomputable def out (a : H → A) (b : H → B) (h : H) : Finset A :=
  (univ.filter (fun t => b t = b h)).image a

noncomputable def width (a : H → A) (b : H → B) : ℕ :=
  univ.sup fun h => (out a b h).card

noncomputable def price (a : H → A) (b : H → B) := Real.log (width a b : ℝ)

noncomputable def dist (a : H → A) (b : H → B) := price a b + price b a

omit [Nonempty H] in
theorem reply (a : H → A) (b : H → B) (h : H) (x : A) :
    x ∈ out a b h ↔ ∃ t, b t = b h ∧ a t = x := by
  simp [out]

omit [Nonempty H] in
theorem local_le (a : H → A) (b : H → B) (h : H) :
    (out a b h).card ≤ width a b := le_sup (f := fun t => (out a b t).card) (mem_univ h)

theorem width_pos (a : H → A) (b : H → B) : 0 < width a b := by
  let h : H := Classical.arbitrary H
  exact lt_of_lt_of_le (card_pos.mpr ⟨a h,(reply a b h _).mpr ⟨h,rfl,rfl⟩⟩) (local_le a b h)

omit [Nonempty H] in
theorem serial_bound (a : H → A) (b : H → B) (c : H → C) :
    width a c ≤ width b c * width a b := by
  apply Finset.sup_le
  intro h _
  let F := fun y : B => (univ.filter (fun t => b t = y)).image a
  have sub : out a c h ⊆ (out b c h).biUnion F := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := (reply a c h x).mp hx
    exact mem_biUnion.mpr ⟨b t,(reply b c h _).mpr ⟨t,ht,rfl⟩,
      mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ y ∈ out b c h, (F y).card := card_biUnion_le
    _ ≤ ∑ _y ∈ out b c h, width a b := by
      apply sum_le_sum
      intro y hy
      obtain ⟨t,_,rfl⟩ := (reply b c h y).mp hy
      exact local_le a b t
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (width a b) (local_le b c h)

theorem nonneg (a : H → A) (b : H → B) : 0 ≤ price a b :=
  Real.log_nonneg (by exact_mod_cast width_pos a b)

theorem serial (a : H → A) (b : H → B) (c : H → C) :
    price a c ≤ price b c + price a b := by
  have u := width_pos a b
  have v := width_pos b c
  have w := width_pos a c
  unfold price
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast serial_bound a b c)

theorem triangle (a : H → A) (b : H → B) (c : H → C) :
    dist a c ≤ dist a b + dist b c := by
  unfold dist
  linarith only [serial a b c,serial c b a]

theorem free (a : H → A) (b : H → B) :
    price a b = 0 ↔ ∀ s t, b s = b t → a s = a t := by
  have u := width_pos a b
  constructor
  · intro e s t h
    have hw : width a b ≤ 1 := by
      by_contra! g
      exact (Real.log_pos (by exact_mod_cast g : (1:ℝ) < width a b)).ne' e
    exact card_le_one.mp ((local_le a b t).trans hw)
      (a s) ((reply a b t _).mpr ⟨s,h,rfl⟩) (a t) ((reply a b t _).mpr ⟨t,rfl,rfl⟩)
  · intro h
    have h1 : width a b ≤ 1 := by
      apply Finset.sup_le
      intro t _
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨i,hi,rfl⟩ := (reply a b t _).mp hx
      obtain ⟨j,hj,rfl⟩ := (reply a b t _).mp hy
      exact h i j (hi.trans hj.symm)
    simp [price,show width a b = 1 by omega]

theorem zero (a : H → A) (b : H → B) :
    dist a b = 0 ↔ ∀ s t, a s = a t ↔ b s = b t := by
  constructor
  · intro e
    unfold dist at e
    have u := nonneg a b
    have v := nonneg b a
    exact fun s t => ⟨(free b a).mp (by linarith) s t,(free a b).mp (by linarith) s t⟩
  · intro h
    unfold dist
    rw [(free a b).mpr (fun s t => (h s t).mpr),(free b a).mpr (fun s t => (h s t).mp),add_zero]

theorem exact_serial (a : H → A) (b : H → B) (c : H → C) :
    price a c = price b c + price a b ↔ width a c = width b c * width a b := by
  have u := width_pos a b
  have v := width_pos b c
  have w := width_pos a c
  unfold price
  rw [← Real.log_mul (by positivity) (by positivity)]
  constructor
  · intro e
    have h := congrArg Real.exp e
    rw [Real.exp_log (by positivity),Real.exp_log (by positivity)] at h
    exact_mod_cast h
  · intro h
    rw [h,Nat.cast_mul]

theorem geodesic (a : H → A) (b : H → B) (c : H → C) :
    dist a c = dist a b + dist b c ↔
    width a c = width b c * width a b ∧ width c a = width b a * width c b := by
  rw [← exact_serial,← exact_serial]
  unfold dist
  constructor
  · intro h
    constructor <;> linarith only [h,serial a b c,serial c b a]
  · rintro ⟨h,g⟩
    linarith

open Filter Topology

theorem block_price (a : H → A) (b : H → B) :
    Tendsto (Operational.rate (width a b)) atTop (𝓝 (price a b)) :=
  Operational.block_limit _ (width_pos a b)

theorem refine_price (a : H → A) (b : H → B) (c : H → C)
    (h : ∀ s t, c s = c t → b s = b t) : price a c ≤ price a b := by
  apply Real.log_le_log (by exact_mod_cast width_pos a c)
  apply Nat.cast_le.mpr
  apply Finset.sup_le
  intro t _
  apply le_trans _ (local_le a b t)
  apply card_le_card
  intro x hx
  obtain ⟨s,m,n⟩ := (reply a c t _).mp hx
  exact (reply a b t _).mpr ⟨s,h _ _ m,n⟩

variable {G D E : Type} [Fintype G] [Nonempty G]

omit [Nonempty H] [Nonempty G] in
theorem out_product (a : H → A) (b : H → B) (d : G → D) (e : G → E) (h : H) (g : G) :
    out (Prod.map a d) (Prod.map b e) (h,g) = out a b h ×ˢ out d e g := by
  ext ⟨x,y⟩
  simp only [reply,mem_product]
  constructor
  · rintro ⟨⟨s,t⟩,u,v⟩
    exact ⟨⟨s,congrArg Prod.fst u,congrArg Prod.fst v⟩,⟨t,congrArg Prod.snd u,congrArg Prod.snd v⟩⟩
  · rintro ⟨⟨s,u,v⟩,⟨t,w,z⟩⟩
    exact ⟨(s,t),Prod.ext u w,Prod.ext v z⟩

theorem independent (a : H → A) (b : H → B) (d : G → D) (e : G → E) :
    price (Prod.map a d) (Prod.map b e) = price a b + price d e := by
  have q : width (Prod.map a d) (Prod.map b e) = width a b * width d e := by
    apply le_antisymm
    · apply Finset.sup_le
      rintro ⟨s,t⟩ _
      rw [out_product,card_product]
      exact Nat.mul_le_mul (local_le a b s) (local_le d e t)
    · obtain ⟨s,_,hs⟩ := exists_mem_eq_sup univ univ_nonempty (fun i => (out a b i).card)
      obtain ⟨t,_,ht⟩ := exists_mem_eq_sup univ univ_nonempty (fun i => (out d e i).card)
      have h := local_le (Prod.map a d) (Prod.map b e) (s,t)
      rw [out_product,card_product,← hs,← ht] at h
      exact h
  have := width_pos a b
  have := width_pos d e
  unfold price
  rw [q,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]

end Xinghan.Branch
