import RecedeWave

namespace Xinghan.Recede
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force
open scoped Classical
variable {S T : ℕ → Prop} {x y u v r s t p q m n k h B H : ℕ}

variable {P : ℕ → Prop}

/-- A single exceptional set controls the union over all eligible regions,
including already grounded entrances. -/
noncomputable def delayed (P : ℕ → Prop) (B : ℕ) :=
  (range B).filter fun r => ∃ S, Region S ∧ Pending P S B ∧ Hits S r

theorem shared (P : ℕ → Prop) (B : ℕ) :
    delayed P B ⊆ shadow P B := by
  intro r d
  obtain ⟨l,S,a,b,t⟩ := mem_filter.mp d
  refine mem_filter.mpr ⟨l,fun v => ?_⟩
  obtain ⟨z,k,y⟩ := a.sink v.1 t
  exact b r (mem_range.mp l) ⟨v.2,z,y,k⟩

theorem total (P : ℕ → Prop) (B : ℕ) : (delayed P B).card ≤ (shadow P B).card :=
  card_le_card (shared P B)

theorem quick (a : Region S) (i : S x)
    (t : (shadow P (B+1)).card < (parents x B).card) : ∃ y ≤ B, Stamp P S y := by
  by_contra! n
  have b : Pending P S (B+1) := fun u l => n u (by omega)
  apply t.not_ge
  refine le_trans (card_le_card ?_) (total P (B+1))
  intro r d
  obtain ⟨l,t⟩ := mem_filter.mp d
  exact mem_filter.mpr ⟨l,S,a,b,x,i,.cons t (.stop _)⟩

end Xinghan.Recede

#print axioms Xinghan.Recede.shared
#print axioms Xinghan.Recede.total
#print axioms Xinghan.Recede.quick
