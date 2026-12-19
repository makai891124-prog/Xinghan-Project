import ForkShort

namespace Xinghan.ForkScale
open PrimeStep PeakDescent Hill CutRange HardCluster Finset Filter
open scoped Classical

def Branch (P : ℕ → Prop) (X a m : ℕ) :=
  Split m ∨ Frequent (fun r => P r ∧ Witness m r) X a m

theorem transfer {P : ℕ → Prop} {X a m : ℕ} (hm : 2 < m)
    (large : (3*X)^2 ≤ m^3)
    (h : Frequent (fun r => P r ∧ Short r) X a m) :
    Branch P X a m := by
  by_cases hs : Split m
  · exact Or.inl hs
  have sub : chosen (fun r => P r ∧ Short r) X m ⊆
      chosen (fun r => P r ∧ Witness m r) X m := by
    intro r hr
    simp only [chosen,mem_filter] at hr ⊢
    obtain ⟨b,p,v⟩ := hr
    obtain ⟨z,e,_⟩ := mem_filter.mp b
    have l := (mem_Ico.mp z).2
    exact ⟨b,p,short_self hm hs e v ((Nat.pow_le_pow_left l.le 2).trans large)⟩
  exact Or.inr (h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_le_card sub))))

theorem branch_split {X a m : ℕ} (hx : 0 < X) (h : Branch JoinAt X a m) :
    Split m := by
  rcases h with e|e
  · exact e
  obtain ⟨_,_,_,_,_,u,w⟩ := frequent_path hx e
  exact (w.2.2.2.2 u).elim

/-- One dilation, arbitrarily many (but finitely many at once) input scales.
For a still unsplit dilate we get many peaks that are themselves locally
incompatible; there is no search for a lower first collision. -/
theorem packet (hc : Clusters) (hp : ∀ k, Plenty k) (ht : Typical Short) (s : ℕ) :
    ∃ C a : ℕ, 0 < C ∧ ∀ P, Typical P →
      ∀ᶠ X : ℕ in atTop, ∀ d : ℕ → ℕ,
        (∀ z < s, 2 < d z ∧ C*d z ≤ X ∧ (3*X)^2 ≤ (d z)^3) →
        ∃ t : ℕ, 0 < t ∧ t ≤ C ∧ ∀ z < s, Branch P X a (t*d z) := by
  obtain ⟨C,a,hc₀,h⟩ := robust hc hp s
  refine ⟨C,a,hc₀,fun P g => ?_⟩
  filter_upwards [h _ (g.and ht)] with X f
  intro d hd
  obtain ⟨t,p,q,k⟩ := f d fun z hz => ⟨by have := (hd z hz).1; omega, (hd z hz).2.1⟩
  refine ⟨t,p,q,fun z hz => ?_⟩
  have ht' := Nat.le_mul_of_pos_left (d z) p
  exact transfer ((hd z hz).1.trans_le ht')
    ((hd z hz).2.2.trans (Nat.pow_le_pow_left ht' 3)) (k z hz)

/-- Alternatively, if the set of violations is thin, then the dilates
must all admit direct binary representations. -/
theorem simultaneous_sums (hc : Clusters) (hp : ∀ k, Plenty k)
    (ht : Typical Short) (hj : Typical JoinAt) (s : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ d : ℕ → ℕ,
        (∀ z < s, 2 < d z ∧ C*d z ≤ X ∧ (3*X)^2 ≤ (d z)^3) →
        ∃ t : ℕ, 0 < t ∧ t ≤ C ∧ ∀ z < s, Split (t*d z) := by
  obtain ⟨C,a,p,f⟩ := packet hc hp ht s
  refine ⟨C,p,?_⟩
  filter_upwards [f JoinAt hj,eventually_gt_atTop 0] with X g hx
  intro d hd
  obtain ⟨t,u,v,m⟩ := g d hd
  exact ⟨t,u,v,fun z hz => branch_split hx (m z hz)⟩

/-- Specialization to one arbitrary large input. The scale X=C*m is
available as soon as m exceeds a fixed bound depending only on C. -/
theorem one (hc : Clusters) (hp : ∀ k, Plenty k) (ht : Typical Short) :
    ∃ C a : ℕ, 0 < C ∧ ∀ P, Typical P →
      ∀ᶠ m : ℕ in atTop, ∃ t : ℕ, 0 < t ∧ t ≤ C ∧ Branch P (C*m) a (t*m) := by
  obtain ⟨C,a,p,f⟩ := packet hc hp ht 1
  refine ⟨C,a,p,fun P g => ?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp (f P g)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop ((3*C)^2),
    eventually_gt_atTop 2] with m h₀ h₁ h₂
  have h₃ : (3*(C*m))^2 ≤ m^3 := by
    rw [← mul_assoc,mul_pow,pow_succ m 2,mul_comm (m^2)]
    exact Nat.mul_le_mul_right _ h₁
  obtain ⟨t,u,v,k⟩ := hM (C*m) (h₀.trans (Nat.le_mul_of_pos_left m p))
    (fun _ => m) (fun _ _ => ⟨h₂,le_rfl,h₃⟩)
  exact ⟨t,u,v,k 0 (by decide)⟩

end Xinghan.ForkScale

