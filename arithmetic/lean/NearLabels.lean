import NearFlight
import NearReserve

namespace Xinghan.Near
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force Recede Flight
open scoped Classical
variable {S P : ℕ → Prop} {x y u v r s t p q m n k h B H a b l M : ℕ}
variable {U V F T J Z : Finset ℕ}

variable {A W : Finset Pair} {i j : Pair} {d K : ℕ}

def loadSet (M : ℕ) (i : Pair) := stem M i.1 ∪ tip i
def Apart (M : ℕ) (U : Finset ℕ) :=
  (∀ r ∈ U, M ≤ r) ∧ ∀ r ∈ U, ∀ s ∈ U, s ≠ r+M ∧ s ≠ r+2*M

theorem Apart.stems (a : Apart M U) (b : r ∈ U) (c : s ∈ U) (j : r ≠ s) :
    Disjoint (stem M r) (stem M s) := by
  have h := a.1 _ b
  have k := a.1 _ c
  have l := a.2 _ b _ c
  have t := a.2 _ c _ b
  apply disjoint_left.mpr
  intro x p q
  simp only [stem,mem_insert,mem_singleton] at p q
  omega

theorem unload (M : ℕ) (U : Finset ℕ) : (U.biUnion (stem M)).card ≤ 3*U.card := by
  have h (r : ℕ) (_ : r ∈ U) : (stem M r).card ≤ 3 := by
    unfold stem
    repeat' refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  have g := sum_le_sum h
  rw [sum_const,smul_eq_mul] at g
  exact card_biUnion_le.trans (g.trans (by omega))

theorem Locked.integral (a : Apart M U) (q : Locked (U.biUnion (stem M)) W)
    (z : ∀ i ∈ W, i.1 ∈ U)
    (g : i ∈ W) (h : j ∈ W) (l : i ≠ j) : Disjoint (loadSet M i) (loadSet M j) := by
  obtain ⟨e,d⟩ := q.2 _ g _ h l
  have b (p : Pair) (u : p ∈ W) : stem M p.1 ⊆ U.biUnion (stem M) :=
    fun _ k => mem_biUnion.mpr ⟨_,z _ u,k⟩
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨a.stems (z _ g) (z _ h) e,((q.1 _ h).mono_right (b _ g)).symm⟩,
    disjoint_union_right.mpr ⟨(q.1 _ g).mono_right (b _ h),d⟩⟩

def Delayed (S : ℕ → Prop) (M r y : ℕ) :=
   Fall r M ∧ Fall r y ∧ Ground y ∧ Hits S M ∧ ¬Hits S y ∧
   (¬Ground M → ¬CanJoin M y) ∧ (Ground M → CanJoin M y)

theorem classify (a : Region S) (w : Entry P S M) (b : Fall r M) (c : Fall r y)
    (l : y < M) (g : Ground y) (p : P y) : Delayed S M r y := by
  have z := w.least _ l p
  refine ⟨b,c,g,w.lands,z,fun m j => ?_,fun u => ⟨0,u,g⟩⟩
  rcases w.compare a with ⟨i,_⟩|⟨t,_⟩
  · exact z (a.joins_hit i j)
  exact m t

theorem almost_all (a : Region S) (w : Entry P S M) (u : Apart M U)
    (j : ∀ i ∈ A, i.1 ∈ U ∧ Fall i.1 M ∧ Fall i.1 i.2 ∧
        i.2 < M ∧ Ground i.2 ∧ P i.2)
    (l : ∀ r ∈ U, K ≤ (A.filter (fun i => i.1=r)).card)
    (b : ∀ z, (A.filter (fun i => z ∈ tip i)).card ≤ d) :
    ∃ W ⊆ A, (U \ W.image Prod.fst).card * K ≤ (6*U.card) * d ∧
      (∀ i ∈ W, Delayed S M i.1 i.2) ∧
      ∀ i ∈ W, ∀ j ∈ W, i ≠ j → Disjoint (loadSet M i) (loadSet M j) := by
  obtain ⟨W,e,p,t⟩ := contract A _ U (unload M U) (fun i h => (j i h).1) l b
  refine ⟨W,e,t,?_,fun _ g _ h q => p.integral u (fun _ s => (j _ (e s)).1) g h q⟩
  intro i v
  obtain ⟨_,x,y,h,g,b⟩ := j i (e v)
  exact classify a w x y h g b

end Xinghan.Near
