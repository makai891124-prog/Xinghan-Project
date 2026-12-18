import TypicalBand

/-! The finite optimization is over arbitrary retained subsets of the full paths.
The uncertainty multiplier v is 1 for late choice, Q/g for early encoding. -/
open Seventh.Path Filter Topology
noncomputable section
namespace Ninth.Typical

def lo {n : ℕ} (s : Finset (Word n)) :=
  if h : s.Nonempty then (s.image count).min' (h.image count) else 0

def hi {n : ℕ} (s : Finset (Word n)) :=
  if h : s.Nonempty then (s.image count).max' (h.image count) else 0

def cap (P Q v : ℝ) {n : ℕ} (s : Finset (Word n)) :=
  P^(hi s) * Q^(n+1-hi s) * v^(hi s-lo s)

variable {n : ℕ} {P Q v p δ ε : ℝ} {s : Finset (Word n)}

theorem lo_mem (h : s.Nonempty) : ∃ a ∈ s, count a = lo s := by
  rw [lo,dite_eq_left h]
  exact Finset.mem_image.mp (Finset.min'_mem _ _)

theorem hi_mem (h : s.Nonempty) : ∃ a ∈ s, count a = hi s := by
  rw [hi,dite_eq_left h]
  exact Finset.mem_image.mp (Finset.max'_mem _ _)

theorem hi_ge {a : Word n} (ha : a ∈ s) : count a ≤ hi s := by
  rw [hi,dite_eq_left ⟨a,ha⟩]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ ha)

theorem endpoints (h : s.Nonempty) : lo s ≤ hi s ∧ hi s ≤ n+1 := by
  obtain ⟨a,ha,ea⟩ := lo_mem h
  obtain ⟨b,_,eb⟩ := hi_mem h
  exact ⟨ea ▸ hi_ge ha,eb ▸ count_le b⟩

theorem early_formula (P Q : ℝ) (g : ℝ) (h : s.Nonempty) :
    cap P Q (Q/g) s = P^(hi s) * Q^(n+1-lo s) / g^(hi s-lo s) := by
  obtain ⟨hl,hh⟩ := endpoints h
  rw [cap,div_pow,← mul_div_assoc,mul_assoc,← pow_add,
    show n+1-hi s+(hi s-lo s)=n+1-lo s by omega]

theorem late_formula (P Q : ℝ) (s : Finset (Word n)) :
    cap P Q 1 s = P^(hi s) * Q^(n+1-hi s) := by simp [cap]

theorem cap_pos (hQ : 0 < Q) (hP : Q ≤ P) (hv : 1 ≤ v) (s : Finset (Word n)) :
    0 < cap P Q v s := by
  have := hQ.trans_le hP
  have := zero_lt_one.trans_le hv
  unfold cap
  positivity

def center (P Q : ℝ) := (Real.log P + Real.log Q)/2
def slope (P Q : ℝ) := (Real.log P - Real.log Q)/2

theorem log_cap (hQ : 0 < Q) (hP : Q ≤ P) (hv : 1 ≤ v) (hs : s.Nonempty) :
    Real.log (cap P Q v s) = center P Q * ((n:ℝ)+1)
      + slope P Q * (2*(hi s:ℝ)-((n:ℝ)+1))
      + Real.log v * ((hi s:ℝ)-(lo s:ℝ)) := by
  have := hQ.trans_le hP
  have := zero_lt_one.trans_le hv
  obtain ⟨hl,hh⟩ := endpoints hs
  rw [cap, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    Nat.cast_sub hh,Nat.cast_sub hl,Nat.cast_add,Nat.cast_one,center,slope]
  ring

theorem best_exists (P Q v p : ℝ) (hd : 0 ≤ δ) (m : ℕ) :
    ∃ t : Finset (Word m), 1-δ ≤ mass p t ∧
      ∀ s : Finset (Word m), 1-δ ≤ mass p s → cap P Q v t ≤ cap P Q v s := by
  let A := (Finset.univ : Finset (Finset (Word m))).filter (fun t => 1-δ ≤ mass p t)
  have hn : A.Nonempty :=
    ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [total_mass]; linarith⟩⟩
  obtain ⟨t,ht,e⟩ := A.exists_min_image (cap P Q v) hn
  exact ⟨t,(Finset.mem_filter.mp ht).2,fun s hs => e s
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)⟩

def best (P Q v p δ : ℝ) (m : ℕ) := if hd : 0 ≤ δ then
  (best_exists P Q v p hd m).choose else (∅ : Finset (Word m))

def optimum (P Q v p δ : ℝ) (m : ℕ) := cap P Q v (best P Q v p δ m)

theorem optimum_spec (P Q v p : ℝ) (hd : 0 ≤ δ) (m : ℕ) :
    1-δ ≤ mass p (best P Q v p δ m) ∧
    ∀ s : Finset (Word m), 1-δ ≤ mass p s → optimum P Q v p δ m ≤ cap P Q v s := by
  rw [optimum,best,dite_eq_left hd]
  exact (best_exists P Q v p hd m).choose_spec

end Ninth.Typical
