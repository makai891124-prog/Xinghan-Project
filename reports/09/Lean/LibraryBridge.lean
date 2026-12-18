import LibraryGrids
import TypicalLimit

/-! A finite register of size K used against a retained set of actual Markov
words. An early decoder may depend on the entire word, including its order. -/

open Fourth Sixth.Response Seventh.Turn Eighth.Reserve
noncomputable section
namespace Ninth.Library

variable {A B D : Op}

open Seventh.Path

variable {X Y : Op} {n : ℕ} {s : Finset (Word n)}

theorem factors_commute (F : Factors X Y) : Commute X Y := by
  change X * Y = Y * X
  have e : ∀ d a b : Op, Commute d a → Commute d b → Commute a b →
      d*a*(d*b) = d*b*(d*a) := by
    intro d a b da db ab
    rw [mul_assoc,mul_assoc d b,← mul_assoc a,← mul_assoc b,
      da.symm.eq,db.symm.eq,mul_assoc d a,mul_assoc d b,ab.eq]
  exact (congrArg₂ (· * ·) F.plus_eq F.minus_eq).trans
    ((e _ _ _ F.da F.db F.ab).trans (congrArg₂ (· * ·) F.minus_eq F.plus_eq).symm)

theorem word_product (e : Commute X Y) (n : ℕ) (b : Bool) (u : Tail n) :
    compose X Y n b u = X ^ Typical.plus n b u * Y ^ (n+1-Typical.plus n b u) := by
  induction n generalizing b with
  | zero => cases b <;> simp [compose,act,Typical.plus]
  | succ n ih =>
    let k := Typical.plus n (u 0) (Fin.tail u)
    have hk : k ≤ n+1 := Typical.count_le (u 0,Fin.tail u)
    rw [compose,ih,Typical.plus]
    change (X ^ k * Y ^ (n+1-k)) * act X Y b =
      X ^ ((if b then 1 else 0)+k) * Y ^ (n+1+1-((if b then 1 else 0)+k))
    cases b
    · change (X ^ k * Y ^ (n+1-k)) * Y = X ^ (0+k) * Y ^ (n+1+1-(0+k))
      rw [zero_add,show n+1+1-k = (n+1-k)+1 by omega,pow_succ Y,mul_assoc]
    · change (X ^ k * Y ^ (n+1-k)) * X = X ^ (1+k) * Y ^ (n+1+1-(1+k))
      rw [mul_assoc,(e.pow_right _).symm.eq,← mul_assoc,add_comm 1 k,
        pow_succ X,show n+1+1-(k+1) = n+1-k by omega]

def Counts (s : Finset (Word n)) := (↑(s.image Typical.count) : Set ℕ)

theorem word_bounds (hs : s.Nonempty) :
    IsLeast (Counts s) (Typical.lo s) ∧ IsGreatest (Counts s) (Typical.hi s) := by
  unfold Counts
  refine ⟨⟨Finset.mem_image.mpr (Typical.lo_mem hs),?_⟩,
    ⟨Finset.mem_image.mpr (Typical.hi_mem hs),?_⟩⟩
  · intro k hk
    rw [Typical.lo,dite_eq_left hs]
    exact Finset.min'_le _ k hk
  · intro k hk
    rw [Typical.hi,dite_eq_left hs]
    exact Finset.le_max' _ k hk

def WordEarly (X Y : Op) (s : Finset (Word n)) (K : ℕ) : Prop :=
  ∃ (e : Site → Fin K) (f : Word n → Fin K → Site),
    ∀ x a, a ∈ s → x - f a (e x) ∈ (compose X Y n a.1 a.2).range

def WordLate (X Y : Op) (s : Finset (Word n)) (K : ℕ) : Prop :=
  ∃ f : Fin K → Site, ∀ a, a ∈ s → ∀ x, ∃ i, x - f i ∈ (compose X Y n a.1 a.2).range

theorem word_early (e : Commute X Y) (s : Finset (Word n)) (K : ℕ) :
    WordEarly X Y s K ↔ Early X Y (n+1) (Counts s) K := by
  classical
  constructor
  · rintro ⟨enc,f,hf⟩
    have sel (k : ℕ) : ∃ a : Word n, k ∈ Counts s → a ∈ s ∧ Typical.count a = k := by
      by_cases h : k ∈ Counts s
      · obtain ⟨a,ha⟩ := Finset.mem_image.mp h
        exact ⟨a,fun _ => ha⟩
      · exact ⟨(true,fun _ => true),fun hh => (h hh).elim⟩
    choose selw hw using sel
    refine ⟨enc,fun k => f (selw k),?_⟩
    intro x k hk
    obtain ⟨ha,he⟩ := hw k hk
    have h := hf x _ ha
    rw [word_product e] at h
    change Typical.plus n (selw k).1 (selw k).2 = k at he
    rwa [he] at h
  · rintro ⟨enc,f,hf⟩
    refine ⟨enc,fun a => f (Typical.count a),?_⟩
    intro x a ha
    rw [word_product e]
    exact hf _ _ (Finset.mem_image_of_mem Typical.count ha)

theorem word_late (e : Commute X Y) (s : Finset (Word n)) (K : ℕ) :
    WordLate X Y s K ↔ Late X Y (n+1) (Counts s) K := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨f,?_⟩
    intro k hk
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hk
    have h := hf a ha
    rw [word_product e] at h
    exact h
  · rintro ⟨f,hf⟩
    refine ⟨f,?_⟩
    intro a ha
    rw [word_product e]
    exact hf _ (Finset.mem_image_of_mem Typical.count ha)

def Feasible (X Y : Op) (early : Bool) (s : Finset (Word n)) (K : ℕ) : Prop :=
  if early then WordEarly X Y s K else WordLate X Y s K

def width (F : Factors X Y) (early : Bool) : ℝ :=
  if early then (count Y : ℝ) / (count F.d : ℝ) else 1

theorem feasible_iff (F : Factors X Y) (hs : s.Nonempty) (early : Bool) (K : ℕ) :
    Feasible X Y early s K ↔
    Typical.cap (count X) (count Y) (width F early) s ≤ (K : ℝ) := by
  obtain ⟨hl,hh⟩ := word_bounds hs
  have hn := (Typical.endpoints hs).2
  cases early
  · change WordLate X Y s K ↔
      Typical.cap (count X) (count Y) 1 s ≤ (K : ℝ)
    rw [word_late (factors_commute F),late_capacity F hh hn,Typical.late_formula]
    norm_cast
  · change WordEarly X Y s K ↔
      Typical.cap (count X) (count Y) ((count Y:ℝ)/count F.d) s ≤ (K : ℝ)
    have hd : 0 < (count F.d : ℝ) := by exact_mod_cast F.positive
    rw [word_early (factors_commute F),early_product F hl hh hn,
      Typical.early_formula _ _ _ hs,div_le_iff₀ (pow_pos hd _)]
    norm_cast

end Ninth.Library
