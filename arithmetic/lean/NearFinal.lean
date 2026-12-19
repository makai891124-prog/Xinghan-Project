import NearLabels
import NearPin

namespace Xinghan.Near
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force Recede Flight
open scoped Classical
variable {S P : ℕ → Prop} {x y u v r s t p q m n k h B H a b l M : ℕ}
variable {U V F T J Z : Finset ℕ}

def Quiet (S : ℕ → Prop) (F : Finset ℕ) : Prop :=
  ∀ r, Defect S r → r ∈ F

def Untouched (P S : ℕ → Prop) (H : ℕ) : Prop :=
  ∀ y < H, P y → ¬Hits S y

noncomputable def pooled (P : ℕ → Prop) (H : ℕ) (F U : Finset ℕ) :=
  U.filter (fun r => ∃ S, Region S ∧ Quiet S F ∧ Untouched P S H ∧ ∃ x, S x ∧ Fall r x)

theorem fenced (p : ∀ r ∈ U, r ∉ F → ∃ y < H, Fall r y ∧ Ground y ∧ P y) :
    pooled P H F U ⊆ F := by
  intro r h
  obtain ⟨i,S,a,q,n,x,g,e⟩ := mem_filter.mp h
  by_contra d
  obtain ⟨y,t,b,m,j⟩ := p r i d
  have v : Gate S r := ⟨.cons b m,x,e,g⟩
  exact d (q r ⟨v,fun c => n _ t j (a.joins_hit g (c _ _ e b))⟩)

theorem clash_at (a : Region S) (v : Entry P S M) (e : S M)
    (f : Fall r M) (g : Fall r y) (k : y < M) (j : P y) (d : Ground y) :
    Defect S r :=
  ⟨⟨.cons g d,M,f,e⟩,fun h => v.least _ k j (a.joins_hit e (h _ _ f g))⟩

end Xinghan.Near

#print axioms Xinghan.Near.chosen
#print axioms Xinghan.Near.visible
#print axioms Xinghan.Near.invisible
#print axioms Xinghan.Near.Entry.pending
#print axioms Xinghan.Near.Entry.compare
#print axioms Xinghan.Near.Walk.toPath
#print axioms Xinghan.Near.Walk.glue
#print axioms Xinghan.Near.length_fits
#print axioms Xinghan.Near.Entry.short
#print axioms Xinghan.Near.clean_up
#print axioms Xinghan.Near.clean_low
#print axioms Xinghan.Near.select
#print axioms Xinghan.Near.Supply.one
#print axioms Xinghan.Near.FlightPair.ne
#print axioms Xinghan.Near.FlightPair.size
#print axioms Xinghan.Near.Supply.pack
#print axioms Xinghan.Near.actual
#print axioms Xinghan.Near.full
#print axioms Xinghan.Near.Entry.deep
#print axioms Xinghan.Near.separate
#print axioms Xinghan.Near.insert_lock
#print axioms Xinghan.Near.choose_lock
#print axioms Xinghan.Near.Locked.rows
#print axioms Xinghan.Near.Locked.seal
#print axioms Xinghan.Near.contract
#print axioms Xinghan.Near.Apart.stems
#print axioms Xinghan.Near.unload
#print axioms Xinghan.Near.Locked.integral
#print axioms Xinghan.Near.classify
#print axioms Xinghan.Near.almost_all
#print axioms Xinghan.Near.small
#print axioms Xinghan.Near.admissible
#print axioms Xinghan.Near.tiny_ground
#print axioms Xinghan.Near.tiny_clash
#print axioms Xinghan.Near.hit_anchor
#print axioms Xinghan.Near.fan_connects
#print axioms Xinghan.Near.reduction
#print axioms Xinghan.Near.fenced
#print axioms Xinghan.Near.clash_at

