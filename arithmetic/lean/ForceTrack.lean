import AllEnd
import BridgePort

namespace Xinghan.Force
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Flight Finset
open scoped Classical

variable {x y u v r p q s t m n k d h l : ℕ} {U V S T F : Finset ℕ}

def shade (x : ℕ) := if x%3=0 then x%2 else 1-x%2
def switch (x y : ℕ) := if x-y=3 then 1 else 0
def toll (x y : ℕ) := if shade x=shade y then 0 else 1
noncomputable def span (x y : ℕ) := if Same x y then 4 else 7
def labels (x y : ℕ) : Finset ℕ := ({x+y,x-y} : Finset ℕ).erase 3
def middle (x y : ℕ) : Finset ℕ := if x=y then ∅ else {x}

theorem as_ray (g : Plain x y) : Ray x y := ⟨g.1.le,g.2⟩

theorem keep (e : Plain x y) : shade x=shade y := by
  have := complement e
  unfold shade
  split_ifs <;> omega

theorem cross (e : Ray x y) (a : x-y=3) : shade x ≠ shade y := by
  have := e.1
  have k : x = y+3 := by omega
  subst x
  unfold shade
  rw [Nat.add_mod y 3 3,Nat.add_mod y 3 2]
  split_ifs <;> omega

theorem ordinary (e : Ray x y) (k : x-y≠3) : Plain x y :=
  ⟨by have := e.1;omega,e.2⟩

theorem skip (e : Plain x y) : switch x y = 0 := by
  unfold switch
  split <;> have := e.1 <;> omega

theorem align (a : Plain x u) (b : Plain v y) :
    span u v=span x y ∧ toll u v=toll x y := by
  have i := complement a
  have j := complement b
  have z : Same u v ↔ Same x y := by unfold Same;omega
  simp [span,toll,z,keep a,keep b]

theorem sibling (a : Ray r x) (b : Ray r y) (l : y < x) :
    (r-x=3 ∧ toll x y=1) ∨ (r-x≠3 ∧ toll x y=0 ∧ Same x y) := by
  have e := a.1
  have w := ordinary b (by omega)
  by_cases n : r-x=3
  · have j : shade x ≠ shade y := by rw [←keep w]; exact (cross a n).symm
    exact .inl ⟨n,by simp [toll,j]⟩
  have v := ordinary a n
  exact .inr ⟨n,by simp [toll,←keep v,←keep w],same_peak v w⟩

/-- Record the internal vertices and all labels other than the prime 3.
The fourth coordinate counts steps whose smaller prime is 3. -/
inductive Track : ℕ → ℕ → ℕ → ℕ → Finset ℕ → Prop where
  | stop (x : ℕ) : Track x x 0 0 ∅
  | cons {x u y n k : ℕ} {S : Finset ℕ} (e : Ray x u) (d : Track u y n k S) :
      Track x y (n+1) (switch x u+k) (labels x u ∪ middle u y ∪ S)

theorem Track.path (g : Track x y n k S) : Drain x y := by
  induction g with
  | stop => exact .stop _
  | cons e _ ih => exact .cons (edge e) ih

theorem Track.parity (g : Track x y n k S) : k%2=toll x y := by
  induction g with
  | stop => simp [toll]
  | @cons x u y n k S e _ ih =>
    by_cases a : x-u=3
    · have v := cross e a
      have s : shade u ≤ 1 := by unfold shade; split <;> omega
      have t : shade x ≤ 1 := by unfold shade; split <;> omega
      have f : shade y ≤ 1 := by unfold shade; split <;> omega
      unfold toll at *
      rw [show switch x u=1 by simp [switch,a],Nat.add_mod]
      split_ifs at * <;> omega
    have p := ordinary e a
    simp only [skip p,zero_add,ih,toll,keep p]

theorem label_size : (labels x y).card ≤ 2 := by
  unfold labels
  exact card_erase_le.trans ((card_insert_le _ _).trans (by simp))

theorem middle_size : (middle x y).card ≤ 1 := by unfold middle;split <;> simp

theorem Track.size (g : Track x y n k S) : S.card ≤ 3*n := by
  induction g with
  | stop => simp
  | cons e _ ih =>
    refine (card_union_le _ _).trans ?_
    exact le_trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      label_size middle_size)) ih) (by omega)

theorem Track.snoc (g : Track x u n k S) (e : Plain u y) :
    ∃ V, Track x y (n+1) k V ∧ V ⊆ S ∪ {u} ∪ labels u y := by
  induction g with
  | stop =>
    have t := Track.cons (as_ray e) (.stop _)
    rw [skip e] at t
    refine ⟨_,t,?_⟩
    simp [middle]
  | @cons x a u n k S f d ih =>
    obtain ⟨V,g,l⟩ := ih e
    refine ⟨_,.cons f g,?_⟩
    intro z hz
    have i : z ∈ V → z ∈ S ∪ {u} ∪ labels u y := fun b => l b
    unfold middle at *
    split_ifs at * <;> simp only [mem_union,mem_singleton,notMem_empty] at * <;> grind

end Xinghan.Force

