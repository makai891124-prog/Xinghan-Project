import SeedBalance
import RowGaps
import PeakBill
namespace Xinghan.StarBirth
open PrimeStep PeakDescent Orbit Absorb Relay Finset
open scoped Classical
variable {x y z u v a b i j q p d r t s m n k B D : ℕ}

theorem prior_test (f : Ray r x) : Fresh r x ↔ PrimeRows.First r x := by
  rw [fresh_test (PrimeRows.edge f),PrimeRows.first_iff]
  refine ⟨fun h => ⟨h.1,f,fun z k => le_of_not_gt (fun d => h.2 z d (PrimeRows.edge k))⟩,?_⟩
  rintro ⟨h,_,u⟩
  refine ⟨h,fun t l e => ?_⟩
  have := e.lt
  have := h.1
  exact l.not_ge (u _ ((ray_iff (by omega : 2 < t)).mpr e))

/-- Either sign of a reflection that is at least three. -/
def Echo (x a : ℕ) := (3 ≤ 2*x-a ∧ (2*x-a).Prime) ∨
    (3 ≤ a-2*x ∧ (a-2*x).Prime)

theorem echo_test (f : Ray r x) (k : 2 < x) :
    Fresh r x ↔ ∀ a, PrimeRows.Old (r+x) a → ¬ Echo x a := by
  have j := f.1
  rw [prior_test f]
  constructor
  · rintro ⟨_,_,h⟩ a b (⟨l,v⟩|⟨l,v⟩)
    · have g : PrimeRows.Old (r+x) (2*x-a) := ⟨l,by omega,v⟩
      exact h (by rw [show 2*x = a+(2*x-a) by omega]; exact PrimeRows.old_sum b g)
    obtain ⟨_,d,e⟩ := b
    exact h ⟨a,a-2*x,l,by omega,d,e,v,.inr (by omega)⟩
  intro h
  refine ⟨k,f,?_⟩
  rintro ⟨a,b,l,d,j,g,e,s⟩
  refine h a ⟨by omega,j,g⟩ ?_
  rcases s with t|t
  · exact .inl ⟨by omega,by rwa [show 2*x-a=b by omega]⟩
  exact .inr ⟨by omega,by rwa [show a-2*x=b by omega]⟩

theorem same_row (z : Seed r) (f : Ray r x) (g : Ray r y) :
    ¬Echo x (r-y) := by
  have e := z.2 x (PrimeRows.edge f)
  have k := ((fresh_test e.1).mp e).1.1
  have := g.1
  exact (echo_test f k).mp e (r-y) ⟨by omega,by omega,g.2.2⟩

theorem old_labels (z : Fresh r x) (k : 2 < r) (g : Ray r y) (u : y < x) :
    ¬Echo x (r+y) := by
  have p := ((fresh_test z.1).mp z).1.1
  exact (echo_test ((ray_iff k).mpr z.1) p).mp z (r+y) ⟨by omega,by omega,g.2.1⟩

theorem no_echo_seed (a : ∀ r, 2 < r → (kids r).Nonempty →
    ∃ x ∈ kids r, x ≤ 2 ∨ ∃ y ∈ kids r, Echo x (r-y)) : ∀ s, ¬Seed s := by
  intro r z
  obtain ⟨u,f⟩ := z.1
  have k := ((fresh_test f).mp (z.2 u f)).1.1
  have := f.lt
  have l : 2 < r := by omega
  obtain ⟨x,h,q⟩ := a r l ⟨u,(kid l).mpr f⟩
  have w := (kid l).mp h
  have := ((fresh_test w).mp (z.2 _ w)).1.1
  rcases q with q|⟨y,v,b⟩
  · omega
  exact same_row z ((ray_iff l).mpr w) ((ray_iff l).mpr ((kid l).mp v)) b

theorem no_seed_equiv (a : ∀ r, ¬Seed r) :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔
     ((∃ r, Fork r) → ∃ x, Naked x) := by
  rw [stars_only]
  constructor
  · rintro f ⟨r,h⟩
    exact (f ⟨_,.inl h⟩).resolve_right fun ⟨s,u,_⟩ => a s u
  rintro f ⟨r,z⟩
  exact .inl (f ⟨r,z.resolve_right (a r)⟩)

theorem distinct (u : Fresh r x) (v : Fresh s x) : r = s := by
  rcases lt_trichotomy r s with l|l|l
  · exact (((fresh_test v.1).mp v).2 _ l u.1).elim
  · exact l
  exact (((fresh_test u.1).mp u).2 _ l v.1).elim

theorem sum_load (B : ℕ) :
    (∑ r ∈ origins B, (kids r).card) ≤ (seats B).card := by
  have fresh : ∀ r ∈ origins B, ∀ x ∈ kids r, Fresh r x := by
    intro r h x g
    exact (mem_filter.mp h).2.2 x (PrimeRows.edge (mem_filter.mp g).2)
  have p : (↑(origins B) : Set ℕ).PairwiseDisjoint kids := by
    intro i l j k ne
    exact disjoint_left.mpr fun x h g => ne (distinct (fresh _ l _ h) (fresh _ k _ g))
  rw [←card_biUnion p]
  apply card_le_card
  intro x z
  obtain ⟨r,v,w⟩ := mem_biUnion.mp z
  have u := fresh r v x w
  exact mem_filter.mpr ⟨mem_range.mpr (u.1.lt.trans (mem_range.mp (mem_filter.mp v).1)),
    ((fresh_test u.1).mp u).1⟩

/-- Only the directions with a first parent need be checked. -/
theorem first_contact_test (a : ∀ r x, 2 < x → Ray r x →
    (∀ t < r, ¬Ray t x) → ∃ y ∈ kids r, Echo x (r-y)) :
    BinaryGoldbach ↔ ParallelogramRigidity := by
  rw [stars_only]
  have k : ∀ r x, ¬Fresh r x := by
    intro r x f
    obtain ⟨z,b⟩ := (fresh_test f.1).mp f
    have := z.1
    have := f.1.lt
    have u : Ray r x := (ray_iff (by omega : 2 < r)).mpr f.1
    obtain ⟨y,h,v⟩ := a r x z.1 u (fun t l g => b t l (PrimeRows.edge g))
    have w : Ray r y := (mem_filter.mp h).2
    have := w.1
    exact (echo_test u z.1).mp f _ ⟨by omega,by omega,w.2.2⟩ v
  rintro ⟨r,u⟩
  rcases u with ⟨x,_,h,_,_⟩|h
  · exact (k _ _ h).elim
  obtain ⟨x,v⟩ := h.1
  exact (k _ _ (h.2 _ v)).elim

end Xinghan.StarBirth

