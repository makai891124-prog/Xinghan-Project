import ForceCone

namespace Xinghan.Force
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset
open scoped Classical

variable {x y u v r p q s t m n k d h l : ℕ} {U V S T F : Finset ℕ}

open Filter

namespace Spread

variable (A : Spread) {f : ℕ → ℕ}

def Regular (f : ℕ → ℕ) :=
  (∀ᶠ i : ℕ in atTop, A.D (f i) ∧ A.P (f i)) ∧ ∀ v, ∀ᶠ i : ℕ in atTop, A.L (f i) v

theorem recorded_iff (h : A.Regular f) : A.Recorded m ↔ Seen f m := by
  constructor
  · rintro ⟨s,k,d⟩
    unfold Seen
    filter_upwards [h.1,h.2 s] with i p v
    exact descend (A.reach _ _ p.1 k v) d
  intro g
  obtain ⟨N,d⟩ := eventually_atTop.mp (Filter.Eventually.and h.1 g)
  have p := d N le_rfl
  exact ⟨_,p.1.2,p.2⟩

theorem blocked (h : A.Regular f) (g : ¬Seen f m) (d : Drain x m) : ¬A.P x :=
  fun k => g ((A.recorded_iff h).mp ⟨_,k,d⟩)

theorem opened (h : A.Regular f) (n : ¬VisibleRoot f) (z : OpenAt r m t)
    (a : Drain u t) : ¬A.P u :=
  A.blocked h (at_open n z) a

theorem profile (h : A.Regular f) (m : ℕ) :
    (Seen f m ∧ ∃ s, A.P s ∧ Drain s m ∧
      (∀ z < s, Drain z m → ¬A.P z) ∧
      ∀ W : Finset ℕ, (∀ x ∈ W, A.L x s) →
        (W.filter (fun x => ¬Drain x m)).card ≤ (W.filter (fun x => ¬A.D x)).card) ∨
    (¬Seen f m ∧ ∀ W : Finset ℕ,
        (W.filter (fun x => Drain x m)).card ≤ (W.filter (fun x => ¬A.P x)).card) := by
  by_cases g : Seen f m
  · obtain ⟨s,p,d,k,e⟩ := A.first_record m ((A.recorded_iff h).mpr g)
    refine .inl ⟨g,s,p,d,k,fun W j => card_le_card ?_⟩
    intro x l
    obtain ⟨v,t⟩ := mem_filter.mp l
    exact mem_filter.mpr ⟨v,fun a => t (e x a (j x v))⟩
  refine .inr ⟨g,fun W => card_le_card ?_⟩
  intro x l
  obtain ⟨v,t⟩ := mem_filter.mp l
  exact mem_filter.mpr ⟨v,A.blocked h g t⟩

theorem root_join (e : Root m) : CanJoin x m ↔ Drain x m := by
  refine ⟨?_,fun k => ⟨m,k,.stop _⟩⟩
  rintro ⟨z,d,v⟩
  cases v with
  | stop => assumption
  | cons a _ => exact (e.2 ((split_iff e.1).mpr ⟨_,a⟩)).elim

theorem multiscale {D P : ℕ → Prop} {L : ℕ → ℕ → Prop}
    (near : ∀ x y, D x → P y → L x y → x ≤ 8*y → Drain x y)
    (hop : ∀ x y, D x → P y → L x y → 8*y < x →
      ∃ z < x, D z ∧ P z ∧ L z y ∧ L x z ∧ x ≤ 8*z)
    (x y : ℕ) (a : D x) (b : P y) (c : L x y) : Drain x y := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases t : x ≤ 8*y
    · exact near x y a b c t
    obtain ⟨z,u,d,p,w,j,g⟩ := hop x y a b c (by omega)
    exact descend (near x z a p j g) (ih z u d w)

end Spread
end Xinghan.Force
