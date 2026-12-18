import LibraryBridge
import TypicalFull

/-! Integer minima over actual encoder/decoder libraries, not a real-valued
relaxation. Length n+1 means one initial symbol plus n transitions. -/

open Fourth Sixth.Response Seventh.Turn Eighth.Reserve
noncomputable section
namespace Ninth.Library

variable {A B D : Op}

open Seventh.Path Filter Topology

variable {X Y : Op} {n : ℕ} {s : Finset (Word n)} {p δ : ℝ}

def hardware (X Y : Op) (early : Bool) (p δ : ℝ) (n : ℕ) (K : ℕ) : Prop :=
  ∃ s : Finset (Word n), 1 - δ ≤ Typical.mass p s ∧ Feasible X Y early s K

def slots (F : Factors X Y) (early : Bool) (s : Finset (Word n)) : ℕ :=
  if early then count (Joint F (n+1) (Typical.lo s) (Typical.hi s))
  else count X ^ Typical.hi s * count Y ^ (n+1-Typical.hi s)

def minimum (F : Factors X Y) (early : Bool) (p δ : ℝ) (n : ℕ) : ℕ :=
  slots F early (Typical.best (count X) (count Y) (width F early) p δ n)

theorem slots_eq (F : Factors X Y) (early : Bool) (hs : s.Nonempty) :
    (slots F early s : ℝ) = Typical.cap (count X) (count Y) (width F early) s := by
  cases early
  · simp only [slots,width,Bool.false_eq_true,ite_false,Typical.late_formula,Nat.cast_mul,Nat.cast_pow]
  · have hd : 0 < (count F.d : ℝ) := by exact_mod_cast F.positive
    simp only [slots,width,ite_true]
    rw [Typical.early_formula _ _ _ hs,eq_div_iff (pow_pos hd _).ne']
    obtain ⟨hl,hh⟩ := Typical.endpoints hs
    exact_mod_cast joint_product F hl hh

theorem minimum_eq (F : Factors X Y) (early : Bool) (p : ℝ)
    (hd : 0 ≤ δ) (hD : δ < 1) (n : ℕ) :
    (minimum F early p δ n : ℝ) =
      Typical.optimum (count X) (count Y) (width F early) p δ n := by
  exact slots_eq F early (Typical.retained_ne hD (Typical.optimum_spec _ _ _ _ hd _).1)

theorem hardware_iff (F : Factors X Y) (early : Bool) (p : ℝ)
    (hd : 0 ≤ δ) (hD : δ < 1) (n K : ℕ) :
    hardware X Y early p δ n K ↔ minimum F early p δ n ≤ K := by
  obtain ⟨hb,min⟩ := Typical.optimum_spec (count X) (count Y) (width F early) p hd n
  rw [← Nat.cast_le (α := ℝ),minimum_eq F early p hd hD]
  constructor
  · rintro ⟨s,hs,hw⟩
    exact (min s hs).trans ((feasible_iff F (Typical.retained_ne hD hs) early K).mp hw)
  · intro h
    exact ⟨_,hb,(feasible_iff F (Typical.retained_ne hD hb) early K).mpr h⟩

theorem discrete_bounds (F : Factors X Y) (early : Bool) :
    0 < (count Y:ℝ) ∧ (count Y:ℝ) ≤ count X ∧ 1 ≤ width F early := by
  have hy := congrArg count F.minus_eq
  have hx := congrArg count F.plus_eq
  rw [count_comp] at hy hx
  have hd : 0 < (count F.d : ℝ) := by exact_mod_cast F.positive
  have pos : 0 < count Y := hy.symm ▸ Nat.mul_pos F.positive F.small
  have ord : count Y ≤ count X := by rw [hx,hy]; exact Nat.mul_le_mul_left _ F.order
  have den : count F.d ≤ count Y := by rw [hy]; exact Nat.le_mul_of_pos_right _ F.small
  refine ⟨by exact_mod_cast pos,by exact_mod_cast ord,?_⟩
  cases early
  · exact le_rfl
  · exact (one_le_div hd).mpr (by exact_mod_cast den)

theorem minimum_limit (F : Factors X Y) (early : Bool)
    (hp : 0 < p) (hP : p < 1) (hd : 0 < δ) (hD : δ < 1) :
    Tendsto (fun n : ℕ => (minimum F early p δ n : ℝ) ^ (1/((n:ℝ)+1))) atTop
      (𝓝 (Real.sqrt ((count X:ℝ)*count Y))) := by
  obtain ⟨hy,hx,hv⟩ := discrete_bounds F early
  simp only [minimum_eq F early p hd.le hD]
  exact Typical.root_limit hy hx hv hp hP hd hD

theorem zero_failure (F : Factors X Y) (early : Bool)
    (hp : 0 < p) (hP : p < 1) (n : ℕ) :
    (minimum F early p 0 n : ℝ) = ((count X:ℝ) * width F early) ^ (n+1) := by
  rw [minimum_eq F early p le_rfl zero_lt_one,Typical.exact_full _ _ _ hp hP]

end Ninth.Library
