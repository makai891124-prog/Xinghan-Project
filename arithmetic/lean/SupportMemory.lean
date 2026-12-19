import Conjectures.Goldbach.Hpz79sBudget
import Mathlib
namespace Xinghan.SupportMemory
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

theorem witness {U A X Y : Finset ℕ} (ha : A ∩ U = X) (hy : Y ⊆ U) :
    Disjoint A Y ↔ Disjoint X Y := by
  rw [← ha,disjoint_left,disjoint_left]
  exact ⟨fun h _ hu hv => h (mem_inter.mp hu).1 hv,
    fun h _ hu hv => h (mem_inter.mpr ⟨hu,hy hv⟩) hv⟩

theorem budget (U : Finset ℕ) (m t d : ℕ) (hd : d < m) (ht : m+t ≤ U.card)
    (hd2 : 2*d ≤ U.card) (P : Finset ℕ) (q : ℕ)
    (row : ℕ → Finset ℕ → ℕ) (label : ℕ → Finset ℕ)
    (h : ∀ p ∈ P, ∀ X ∈ U.powersetCard m, label (row p X) ∩ U = X)
    (enc : ℕ → ℕ → Fin q) (dec : ℕ → Fin q → Finset ℕ → Prop) :
    let L := U.powersetCard m
    let R := U.powersetCard t
    let a := Nat.choose (U.card - m) t - Nat.choose (U.card - m - (d+1)) t
    P.card * a * (L.card - q * Nat.choose U.card d) ≤
      ∑ p ∈ P, ∑ X ∈ L,
        (R.filter fun Y => ¬ (dec p (enc p (row p X)) Y ↔ Disjoint (label (row p X)) Y)).card := by
  classical
  have s := Conjectures.Goldbach.Hpz79sBudget U m t d hd ht hd2 P q
    (fun p X => enc p (row p X)) dec
  dsimp only at s ⊢
  refine s.trans_eq (sum_congr rfl fun p hp => sum_congr rfl fun X hx => ?_)
  congr 1
  refine filter_congr fun Y hy => ?_
  rw [witness (h p hp X hx) (mem_powersetCard.mp hy).1]

theorem exact_memory (U : Finset ℕ) (m q : ℕ)
    (row : Finset ℕ → ℕ) (label : ℕ → Finset ℕ)
    (h : ∀ X ∈ U.powersetCard m, label (row X) ∩ U = X)
    (enc : ℕ → Fin q) (dec : Fin q → ℕ → Prop)
    (hc : ∀ X ∈ U.powersetCard m, ∀ i ∈ U, dec (enc (row X)) i ↔ i ∈ label (row X)) :
    Nat.choose U.card m ≤ q := by
  let L := U.powersetCard m
  have hi : Set.InjOn (fun X => enc (row X)) (L : Set (Finset ℕ)) := by
    intro X hx Y hy e
    change enc (row X) = enc (row Y) at e
    rw [← h X hx,← h Y hy]
    ext i
    simp only [mem_inter]
    by_cases hu : i ∈ U
    · rw [← hc X hx i hu,← hc Y hy i hu,e]
    · simp [hu]
  have hh := card_image_of_injOn hi
  have hs := card_le_univ (L.image fun X => enc (row X))
  rw [hh,Fintype.card_fin] at hs
  simpa [L,card_powersetCard] using hs

theorem pair_gain (a b c j : ℝ) (h : j = c-a-b+1)
    (ha : |a| ≤ 1/16) (hb : |b| ≤ 1/16) (hc : |c| ≤ 1/16) : 13/16 ≤ j := by
  linarith [(abs_le.mp ha).2,(abs_le.mp hb).2,(abs_le.mp hc).1]

theorem spare (x y z : ℝ) (hx : x < 5/24) (hy : y < 5/24)
    (hz : z ≤ 1/12) : x+y+z < 1/2 := by linarith

theorem deficit (n m r : ℕ) (_hm : m ≤ n) (hr : r < n - m)
    (s : ℕ) (hs : s < Nat.choose n m) :
    0 < (Nat.choose (n-m) 1 - Nat.choose (n-m-(r+1)) 1) * (Nat.choose n m - s) := by
  simp only [Nat.choose_one_right]
  exact Nat.mul_pos (by omega) (by omega)
end Xinghan.SupportMemory
