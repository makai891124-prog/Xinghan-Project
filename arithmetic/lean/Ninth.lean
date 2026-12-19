import Reduction
import PairShadow
namespace Xinghan.Ninth
open Finset

def whole (n : ℕ) := (Icc 1 n).filter (fun p => p.Prime ∧ (n-p).Prime)
def left (n : ℕ) := (whole n).filter (fun p => 9*p < n)
def right (n : ℕ) := (whole n).filter (fun p => 9*(n-p) < n)

theorem edge_cover (n j : ℕ) (hj : 9 ≤ j)
    (free : ∀ p ∈ windows n j, ¬ (n-p).Prime) :
    whole n ⊆ left n ∪ right n := by
  intro p hp
  obtain ⟨hI,hp',hq⟩ := mem_filter.mp hp
  have h := mem_Icc.mp hI
  have hq2 := hq.two_le
  by_cases h₁ : 9*p < n
  · exact mem_union_left _ (mem_filter.mpr ⟨hp,h₁⟩)
  by_cases h₂ : 9*(n-p) < n
  · exact mem_union_right _ (mem_filter.mpr ⟨hp,h₂⟩)
  exfalso
  apply free p _ hq
  have ha := Nat.mul_le_mul_right p hj
  have hb := Nat.mul_le_mul_right (n-p) hj
  rw [Nat.mul_sub j] at hb
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by omega),hp',by omega,?_⟩
  rw [Nat.sub_mul,one_mul]
  omega

theorem reflect_card (n : ℕ) : (right n).card ≤ (left n).card := by
  apply card_le_card_of_injOn (fun p => n-p)
  · intro p hp
    obtain ⟨hp,h₁⟩ := mem_filter.mp hp
    obtain ⟨hI,hp',hq⟩ := mem_filter.mp hp
    have hq2 := hq.two_le
    have hpN := (mem_Icc.mp hI).2
    change n-p ∈ left n
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩,hq,?_⟩,h₁⟩
    simpa [Nat.sub_sub_self hpN] using hp'
  · intro p hp q hq he
    have h₁ := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
    have h₂ := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).2
    change n-p = n-q at he
    omega

theorem cap (n j : ℕ) (hj : 9 ≤ j) (hn : j^3 < n) (h4 : 4 ∣ n)
    (hc : certificate n j) : Orbit.pairs n ≤ 2*(left n).card := by
  have h := edge_cover n j hj (noPairOfCertificate n j (by omega) hn h4 hc)
  change (whole n).card ≤ _
  exact (card_le_card h).trans ((card_union_le _ _).trans (by have := reflect_card n; omega))

def sparse (n : ℕ) (H : ℝ) := (Orbit.pairs n : ℝ) < (19/20 : ℝ) * H

theorem inevitable (n j : ℕ) (hj : 9 ≤ j) (hn : j^3 < n) (h4 : 4 ∣ n)
    (hc : certificate n j) (H : ℝ) (hH : 0 < H)
    (upper : ((left n).card : ℝ) ≤ (23/50 : ℝ)*H) : sparse n H := by
  have hh : (Orbit.pairs n : ℝ) ≤ 2*((left n).card : ℝ) := by
    exact_mod_cast cap n j hj hn h4 hc
  unfold sparse
  linarith

theorem unbounded (H : ℕ → ℝ) (M : ℕ)
    (h : ∀ n ≥ M, 4 ∣ n → 0 < H n ∧ ((left n).card : ℝ) ≤ (23/50 : ℝ)*H n)
    (hp : Prepared) :
    ∀ K : ℕ, ∃ n ≥ K, 4 ∣ n ∧ LocalGRH n ∧ sparse n (H n) := by
  intro K
  obtain ⟨n,_,hle,hn,h4,_,hg,w,h1,hw,hc⟩ := hp 9 (by decide) (max M K)
  have ht := h n ((le_max_left _ _).trans hle) h4
  exact ⟨n,(le_max_right _ _).trans hle,h4,hg,
    inevitable n 9 le_rfl hn h4 ⟨w,⟨h1,hw⟩,hc⟩ _ ht.1 ht.2⟩
end Xinghan.Ninth
