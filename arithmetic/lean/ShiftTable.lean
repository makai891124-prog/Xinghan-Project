import ShiftCube
namespace Xinghan.StarBirth
open PrimeStep PeakDescent Orbit Absorb Relay Finset
open scoped Classical
variable {x y z u v a b i j q p d r t s m n k B D : ℕ}


variable (R : ℕ → ℕ → Prop)
variable {U V : Finset ℕ}

noncomputable def miss (U D : Finset ℕ) :=
  U.filter (fun x => ∀ d ∈ D, ¬R x d)

theorem thin_step (ne : V.Nonempty)
    (h : ∀ x ∈ U, t ≤ (V.filter (R x)).card) :
    ∃ d ∈ V, (U.filter (fun x => ¬ R x d)).card * V.card ≤ U.card * (V.card-t) := by
  let cost := fun d => (U.filter (fun x => ¬R x d)).card
  obtain ⟨d,a,b⟩ := exists_min_image V cost ne
  have c := sum_le_sum b
  have u : ∑ d ∈ V, cost d = ∑ x ∈ U, (V.filter (fun d => ¬R x d)).card := by
    simp only [cost,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
  have j : ∀ x ∈ U, (V.filter (fun d => ¬R x d)).card ≤ V.card-t := by
    intro x v
    have := card_filter_add_card_filter_not (s := V) (R x)
    have := h x v
    omega
  rw [sum_const,smul_eq_mul,u,mul_comm] at c
  exact ⟨d,a,c.trans ((sum_le_sum j).trans (by simp))⟩

theorem thin (ne : V.Nonempty)
    (h : ∀ x ∈ U, t ≤ (V.filter (R x)).card) (k : ℕ) :
    ∃ D ⊆ V, D.card ≤ k ∧ (miss R U D).card * V.card^k ≤ U.card * (V.card-t)^k := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,by simp [miss]⟩
  | succ k ih =>
    obtain ⟨D,j,b,c⟩ := ih
    obtain ⟨d,a,u⟩ := thin_step R (U := miss R U D) ne (fun x v => h x (mem_filter.mp v).1)
    have g : miss R U (insert d D) = (miss R U D).filter (fun x => ¬R x d) := by
      ext x
      simp [miss]
      tauto
    refine ⟨insert d D,insert_subset a j,(card_insert_le d D).trans (Nat.succ_le_succ b),?_⟩
    rw [g]
    calc
      _ = ((miss R U D).filter (fun x => ¬R x d)).card * V.card * V.card^k :=
        by rw [pow_succ]; ring
      _ ≤ ((miss R U D).card * (V.card-t)) * V.card^k := Nat.mul_le_mul_right _ u
      _ = ((miss R U D).card * V.card^k) * (V.card-t) := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ c).trans (by rw [pow_succ, mul_assoc])

theorem table (ne : V.Nonempty)
    (h : ∀ x ∈ U, t ≤ (V.filter (R x)).card)
    (k : ℕ) (cost : U.card * (V.card-t)^k < V.card^k) :
    ∃ D ⊆ V, D.card ≤ k ∧ ∀ x ∈ U, ∃ d ∈ D, R x d := by
  obtain ⟨D,f,b,c⟩ := thin R ne h k
  refine ⟨D,f,b,fun x v => ?_⟩
  by_contra! u
  have p : 1 ≤ (miss R U D).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨v,u⟩⟩
  exact cost.not_ge ((show V.card^k ≤ (miss R U D).card * V.card^k by
    simpa only [one_mul] using Nat.mul_le_mul_right (V.card^k) p).trans c)

noncomputable def band (B : ℕ) := (Icc B (4*B)).filter (fun a => a%2=1)

theorem uniform (ne : V.Nonempty)
    (h : ∀ n ∈ band B, t ≤ (V.filter (fun d => (n+2*d).Prime)).card)
    (k : ℕ) (cost : (band B).card * (V.card-t)^k < V.card^k) :
    ∃ D ⊆ V, D.card ≤ k ∧ ∀ r, B ≤ r → r ≤ 2*B → Covers r D := by
  obtain ⟨D,f,b,c⟩ := table (fun n d => (n+2*d).Prime) ne
      (U := band B) (t := t) (by
        intro x v
        have aux (w : ℕ → Prop) (a b : DecidablePred w) :
            (@Finset.filter _ w a V).card = (@Finset.filter _ w b V).card := by
          rw [Subsingleton.elim a b]
        exact (h x v).trans (aux _ _ _).le) k cost
  refine ⟨D,f,b,fun r l u a z w p => ?_⟩
  have := p.eq_two_or_odd.resolve_left (by omega)
  have j : 2*r-a ∈ band B := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  obtain ⟨d,i,g⟩ := c _ j
  exact ⟨d,i,by rwa [show 2*(r+d)-a=2*r-a+2*d by omega]⟩

end Xinghan.StarBirth

