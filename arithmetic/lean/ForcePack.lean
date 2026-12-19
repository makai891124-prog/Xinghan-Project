import ForceBands

namespace Xinghan.Force
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Flight Finset
open scoped Classical

variable {x y u v r p q s t m n k d h l : ℕ} {U V S T F : Finset ℕ}

variable {a b : ℕ}
def Packed (x y k : ℕ) := ∃ W : Finset (Finset ℕ),
  W.card=k ∧ (∀ S ∈ W, Good x y S) ∧ ∀ S ∈ W, ∀ T ∈ W, S≠T → Disjoint S T

theorem pack (w : Channel x y a b l) (g : HighSupply x a l)
    (j : LowSupply y b l) (h : k ≤ l) : Packed x y k := by
  induction k with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    obtain ⟨W,c,t,d⟩ := ih (by omega)
    let R := W.biUnion id
    have cap : R.card ≤ 21*l := by
      refine card_biUnion_le.trans ?_
      have z := sum_le_sum (s:=W) (fun S a => (t S a).small)
      rw [sum_const,smul_eq_mul,c] at z
      exact le_trans z (by omega)
    obtain ⟨S,f,o⟩ := wire w g j cap
    have p (T) (u : T ∈ W) : Disjoint S T := by
      exact o.mono_right (fun i a => mem_biUnion.mpr ⟨T,u,a⟩)
    have v : S ∉ W := by
      intro n
      obtain ⟨i,q⟩ := f.1
      exact disjoint_left.mp (p _ n) q q
    refine ⟨insert S W,by rw [card_insert_of_notMem v,c],?_,?_⟩
    · intro T u
      rcases mem_insert.mp u with e|e
      · exact e.symm ▸ f
      exact t _ e
    intro T u V v z
    rcases mem_insert.mp u with e|e <;> rcases mem_insert.mp v with q|q
    · exact (z (e.trans q.symm)).elim
    · subst T; exact p _ q
    · subst V; exact (p _ e).symm
    exact d _ e _ q z

theorem forced (w : Channel x y a b l) (g : HighSupply x a l)
    (j : LowSupply y b l) : Drain x y := by
  obtain ⟨_,⟨_,_,_,t⟩,_⟩ := wire w g j (F:=∅) (by simp)
  exact t.path

theorem sibling_paths (w : Channel x y a b l) (g : HighSupply x a l)
    (j : LowSupply y b l) (e : Ray r x) (f : Ray r y) (z : y < x) :
    (r-x=3 ∧ (∀ n k S, Track x y n k S → k%2=1) ∧
      ∃ n ≤ 7, ∃ S, Track x y n 1 S) ∨
    (r-x≠3 ∧ ∃ n ≤ 4, ∃ S, Track x y n 0 S) := by
  obtain ⟨S,⟨_,n,v,t⟩,_⟩ := wire w g j (F:=∅) (by simp)
  rcases sibling e f z with ⟨p,q⟩|⟨p,q,i⟩
  · rw [q] at t
    exact .inl ⟨p,fun _ _ _ h => h.parity.trans q,n,
      by unfold span at v;split at v <;> omega,S,t⟩
  rw [q] at t
  have a : span x y=4 := by simp [span,i]
  exact .inr ⟨p,n,v.trans a.le,S,t⟩

theorem sibling_join (w : Channel x y a b l) (g : HighSupply x a l)
    (j : LowSupply y b l) : CanJoin x y :=
  ⟨y,forced w g j,.stop _⟩

end Xinghan.Force

