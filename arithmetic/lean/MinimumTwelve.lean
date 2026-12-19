import NoEleven
import TwelveWitness
namespace Xinghan.Twelve
open Finset

def Evidence (N : ℕ) (I : Finset ℕ) : Prop :=
  I ⊆ activeRows N 3 ∧ (∀ p ∈ I, Even N p) ∧ Forces N I

theorem lower (N : ℕ) (hn : 27 < N) (I : Finset ℕ) (h : Evidence N I) :
    12 ≤ I.card := by
  by_contra! lt
  obtain ⟨w,hw,small⟩ := eleven N hn I h.1 h.2.1 (by omega)
  exact small.not_ge (h.2.2 _ hw)

theorem example_full : Evidence 1000000000000 sample :=
  ⟨fun p hp => (members p hp).1,fun p hp => (members p hp).2,sample_cost⟩

theorem exact_minimum :
    IsLeast {k : ℕ | ∃ N : ℕ, 27 < N ∧ ∃ I, Evidence N I ∧ I.card = k} 12 ∧
    IsLeast {k : ℕ | ∃ I, Evidence 1000000000000 I ∧ I.card = k} 12 := by
  constructor
  · refine ⟨⟨1000000000000,by decide,sample,example_full,sample_card⟩,?_⟩
    rintro k ⟨N,hn,I,e,rfl⟩
    exact lower N hn I e
  · refine ⟨⟨sample,example_full,sample_card⟩,?_⟩
    rintro k ⟨I,e,rfl⟩
    exact lower _ (by decide : 27 < 1000000000000) I e

end Xinghan.Twelve
