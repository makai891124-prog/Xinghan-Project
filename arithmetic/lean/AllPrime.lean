import AllSchedule
import AllObserve

namespace Xinghan.InfiniteRows
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate PrimeRows Late Finset Filter
open scoped Classical
variable {p q r m x y z a b t N B H i : ℕ} {F : ℕ → ℕ}

abbrev Token := ℕ × Bool
def small (p : ℕ) (t : Token) := (p-t.1)/2
def large (p : ℕ) (t : Token) := (p+t.1)/2
def ends (p : ℕ) (t : Token) : Finset ℕ := {small p t,large p t}

def overlaps (P : ℕ → ℕ) (j : ℕ) (t : Token) (k : ℕ) (s : Token) : Prop :=
  ∃ x ∈ ends (P j) t, x ∈ ends (P k) s

def valid (p : ℕ) (t : Token) : Prop := p.Prime ∧ t.1.Prime ∧ 3 ≤ t.1 ∧ t.1 < p

def mate (p x : ℕ) := (p-2*x) + (2*x-p)
def copies (q : ℕ) : Finset Token := {(q,false),(q,true)}

variable {P : ℕ → ℕ} {A : ℕ → Finset Token} {s : Token}

theorem mate_eq (a : valid p s) (u : x ∈ ends p s) : s.1=mate p x := by
  obtain ⟨h,k,l,d⟩ := a
  have op := h.eq_two_or_odd.resolve_left (by omega)
  have oq := k.eq_two_or_odd.resolve_left (by omega)
  simp only [ends,mem_insert,mem_singleton,small,large] at u
  unfold mate
  omega

theorem token_ray (a : valid p s) : Ray (large p s) (small p s) := by
  obtain ⟨h,k,l,d⟩ := a
  have op := h.eq_two_or_odd.resolve_left (by omega)
  have oq := k.eq_two_or_odd.resolve_left (by omega)
  unfold large small Ray
  exact ⟨by omega,by rwa [show (p+s.1)/2+(p-s.1)/2=p by omega],
    by rwa [show (p+s.1)/2-(p-s.1)/2=s.1 by omega]⟩

theorem copy_mem {q : ℕ} (a : s.1=q) : s ∈ copies q := by
  subst q
  rcases s with ⟨p,t⟩
  cases t <;> simp [copies]

theorem copy_card (q : ℕ) : (copies q).card=2 := by simp [copies]

theorem hit_four (v : ∀ j, ∀ t ∈ A j, valid (P j) t) (j : ℕ) (t : Token) (k : ℕ) :
    ((A k).filter (overlaps P j t k)).card ≤ 4 := by
  let f := fun x => copies (mate (P k) x)
  have u : (A k).filter (overlaps P j t k) ⊆ (ends (P j) t).biUnion f := by
    intro z hz
    obtain ⟨a,x,b,d⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨x,b,copy_mem (mate_eq (v k _ a) d)⟩
  refine (card_le_card u).trans (card_biUnion_le.trans ?_)
  have g : (ends (P j) t).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  simp only [f,copy_card,sum_const,smul_eq_mul]
  omega

/-- Tokens for the same partner give precisely two resources. -/
theorem twice {T : ℕ → Token} (e : Function.Injective T) (S : Finset ℕ) (q : ℕ) :
    (S.filter (fun i => (T i).1=q)).card ≤ 2 := by
  rw [←card_image_of_injective _ e,←copy_card q]
  apply card_le_card
  intro s h
  obtain ⟨i,v,rfl⟩ := mem_image.mp h
  exact copy_mem (mem_filter.mp v).2

/-- Within an index window capped at nine tenths, one copy
of each prime can never serve all rows, even after a finite offset. -/
theorem no_single (M : ℕ) (A Q : ℕ → ℕ)
    (h : ∀ i, ∃ j, 10*j ≤ 9*(M+i) ∧ Q i=A j) : ¬Function.Injective Q := by
  let B := 10*(M+2)
  intro g
  have d : (range B).image Q ⊆ (range (B-1)).image A := by
    intro x hx
    obtain ⟨i,k,rfl⟩ := mem_image.mp hx
    have u := mem_range.mp k
    obtain ⟨j,l,v⟩ := h i
    exact mem_image.mpr ⟨j,mem_range.mpr (by unfold B at *;omega),v.symm⟩
  have k := (card_le_card d).trans card_image_le
  rw [card_image_of_injective _ g,card_range,card_range] at k
  unfold B at k
  omega

end Xinghan.InfiniteRows

