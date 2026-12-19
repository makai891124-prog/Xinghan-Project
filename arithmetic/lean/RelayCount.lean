import RelayStep
namespace Xinghan.Relay
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force Recede Near Pedigree
open scoped Classical
variable {x y u v r s t p q m n k h B H R d a b i j l M : ℕ}
variable {A V U F T J Z : Finset ℕ}

variable {F₀ : ℕ → Finset ℕ}

theorem balance (z : Roth M h) (g : Captures A F₀) (a : A ⊆ range R)
    (p : ∀ x ∈ A, (F₀ x).card ≤ k) :
    A.card*(B-M*k)*M ≤ B*((R+M*B)*h) := by
  let D := Icc 1 B
  have c : D.card = B := by simp [D]
  have low : ∀ x ∈ A, B-M*k ≤ (D.filter fun s => Safe M s (F₀ x)).card := by
    intro x v
    have l := unsafe_count (M:=M) (B:=B) (p x v)
    have u := card_filter_add_card_filter_not (s:=D) (fun s => Safe M s (F₀ x))
    rw [c] at u
    unfold D at u ⊢
    omega
  have top : ∀ s ∈ D, (A.filter fun x => Safe M s (F₀ x)).card*M ≤ (R+M*B)*h := by
    intro s u
    exact safe_upper z g a (mem_Icc.mp u).1 (mem_Icc.mp u).2
  have swap : (∑ x ∈ A, (D.filter fun s => Safe M s (F₀ x)).card) =
      ∑ s ∈ D, (A.filter fun x => Safe M s (F₀ x)).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
  have q := Nat.mul_le_mul_right M (sum_le_sum low)
  rw [swap,sum_const,smul_eq_mul,sum_mul] at q
  exact q.trans ((sum_le_sum top).trans (by simp [c]))

noncomputable def row (r : ℕ) (F : Finset ℕ) : Finset ℕ :=
  (range r).filter (fun x => ∀ t ∈ F, Ray r (x+t))

noncomputable def choices (r : ℕ) (F : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (Icc 1 r).filter (fun d => ∀ t ∈ F, Ray (r-d) (x+t))

theorem lower (v : d ≤ x) (p : Ray r (x-d+t)) (q : Ray r (x+d+t)) :
    Ray (r-d) (x+t) := by
  obtain ⟨l,g,_⟩ := p
  obtain ⟨a,_,b⟩ := q
  exact ⟨by omega,by convert g using 1;omega,by convert b using 1;omega⟩

theorem covers (l : A ⊆ row r F) : Captures A (choices r F) := by
  intro x _ d h k a b
  obtain ⟨u,p⟩ := mem_filter.mp (l a)
  obtain ⟨v,q⟩ := mem_filter.mp (l b)
  have := mem_range.mp v
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h,by omega⟩,fun t f => lower k (p _ f) (q _ f)⟩

noncomputable def rare (r k : ℕ) (F : Finset ℕ) : Finset ℕ :=
  (row r F).filter (fun x => (choices r F x).card ≤ k)

theorem count (z : Roth M h) (r k B : ℕ) (F : Finset ℕ) :
    (rare r k F).card*(B-M*k)*M ≤ B*((r+M*B)*h) :=
  balance z (covers (filter_subset _ _)) (fun _ a => (mem_filter.mp (mem_filter.mp a).1).1)
    (fun _ a => (mem_filter.mp a).2)

theorem old (t : d ∈ choices r F x) (u : a ∈ F) (v : b ∈ F) :
    Link (r-1) (x+a) (x+b) := by
  obtain ⟨j,k⟩ := mem_filter.mp t
  have hr := (k _ u).1
  have hp := (mem_Icc.mp j).1
  have z : 2 < r-d := by omega
  exact .down ((ray_iff z).mp (k _ v)) (by omega)
    (.up ((ray_iff z).mp (k _ u)) (by omega) .stop)

theorem conflict (u : a ∈ F) (v : b ∈ F) (p : x ∈ row r F)
    (q : ¬ Link (r-1) (x+a) (x+b)) : x ∈ rare r 0 F := by
  refine mem_filter.mpr ⟨p,?_⟩
  by_contra! j
  obtain ⟨d,t⟩ := card_pos.mp j
  exact q (old t u v)

end Xinghan.Relay
