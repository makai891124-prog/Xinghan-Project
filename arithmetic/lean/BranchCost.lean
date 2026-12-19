import Mathlib

namespace Xinghan.BranchCost
open Finset
variable {Ω α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
noncomputable section

def seen (S : Finset Ω) (a : Ω → α) (b : Ω → β) (x : α) :=
  (S.filter fun i => a i = x).image b
def width (S : Finset Ω) (a : Ω → α) (b : Ω → β) :=
  S.sup fun i => (seen S a b (a i)).card

theorem contains (S : Finset Ω) (a : Ω → α) (b : Ω → β) (x : α) (y : β) :
    y ∈ seen S a b x ↔ ∃ i ∈ S, a i = x ∧ b i = y := by
  simp only [seen, mem_image, mem_filter, and_assoc]

theorem point_bound (S : Finset Ω) (a : Ω → α) (b : Ω → β) (x : α) :
    (seen S a b x).card ≤ width S a b := by
  by_cases h : (seen S a b x).Nonempty
  · obtain ⟨y,hy⟩ := h
    obtain ⟨i,hi,rfl,_⟩ := (contains _ _ _ _ _).mp hy
    exact le_sup (f := fun j => (seen S a b (a j)).card) hi
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

theorem refine_cover (S : Finset Ω) (a : Ω → α) (b : Ω → β) (c : Ω → γ) (x : α) :
    seen S a c x ⊆ (seen S a b x).biUnion (seen S b c) := by
  intro z hz
  obtain ⟨i,hi,hx,hz⟩ := (contains _ _ _ _ _).mp hz
  exact mem_biUnion.mpr ⟨b i, (contains _ _ _ _ _).mpr ⟨i,hi,hx,rfl⟩,
    (contains _ _ _ _ _).mpr ⟨i,hi,rfl,hz⟩⟩

theorem through (S : Finset Ω) (a : Ω → α) (b : Ω → β) (c : Ω → γ) :
    width S a c ≤ width S a b * width S b c := by
  unfold width at *
  apply Finset.sup_le
  intro i _
  have h := refine_cover S a b c (a i)
  calc
    _ ≤ _ := card_le_card h
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _j ∈ seen S a b (a i), width S b c :=
      sum_le_sum fun j _ => point_bound S b c j
    _ = (seen S a b (a i)).card * width S b c := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (point_bound S a b (a i))

theorem one_le (S : Finset Ω) (h : S.Nonempty) (a : Ω → α) (b : Ω → β) :
    1 ≤ width S a b := by
  obtain ⟨i,hi⟩ := h
  exact le_trans (card_pos.mpr ⟨b i,(contains _ _ _ _ _).mpr ⟨i,hi,rfl,rfl⟩⟩)
    (point_bound S a b (a i))

theorem zero_iff (S : Finset Ω) (a : Ω → α) (b : Ω → β) :
    width S a b ≤ 1 ↔ ∀ i ∈ S, ∀ j ∈ S, a i = a j → b i = b j := by
  constructor
  · intro h i hi j hj he
    apply card_le_one.mp ((point_bound S a b (a j)).trans h)
    · exact (contains _ _ _ _ _).mpr ⟨i,hi,he,rfl⟩
    exact (contains _ _ _ _ _).mpr ⟨j,hj,rfl,rfl⟩
  intro h
  apply Finset.sup_le
  intro i _
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨j,hj,hxj,rfl⟩ := (contains _ _ _ _ _).mp hx
  obtain ⟨k,hk,hyk,rfl⟩ := (contains _ _ _ _ _).mp hy
  exact h j hj k hk (hxj.trans hyk.symm)

def dist (S : Finset Ω) (a : Ω → α) (b : Ω → β) :=
  Real.log (width S a b) + Real.log (width S b a)

theorem triangle (S : Finset Ω) (h : S.Nonempty) (a : Ω → α) (b : Ω → β) (c : Ω → γ) :
    dist S a c ≤ dist S a b + dist S b c := by
  have pos {δ ν : Type} [DecidableEq δ] [DecidableEq ν] (f : Ω → δ) (g : Ω → ν) :
      (0:ℝ) < width S f g := by exact_mod_cast (one_le S h f g : 0 < width S f g)
  have aux {δ ν υ : Type} [DecidableEq δ] [DecidableEq ν] [DecidableEq υ]
      (f : Ω → δ) (g : Ω → ν) (k : Ω → υ) :
      Real.log (width S f k) ≤ Real.log (width S f g) + Real.log (width S g k) := by
    rw [← Real.log_mul (pos f g).ne' (pos g k).ne']
    exact Real.log_le_log (pos f k) (by exact_mod_cast through S f g k)
  unfold dist
  linarith [aux a b c,aux c b a]

end
end Xinghan.BranchCost
