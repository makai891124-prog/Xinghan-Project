import OldBudget
namespace Xinghan.StarBirth
open PrimeStep PeakDescent Orbit Absorb Relay Finset
open scoped Classical
variable {x y z u v a b i j q p d r t s m n k B D : ℕ}

theorem born (h : Seed s) : Holds s s := by
  intro t m v
  rcases seed_quiet h v with a|a
  · omega
  have := a.lt
  rcases m with k|k
  · exact ((h.2 t a).2 (.inl k)).elim
  exact ((h.2 t a).2 (.inr (.inl ⟨by omega,k.1⟩))).elim

theorem retire (h : Seed s) : ¬ Holds B s ↔ ∃ r ≤ B, Fee r s := by
  constructor
  · intro k
    have v : ∃ r, ¬Holds r s := ⟨_,k⟩
    have j : s < Nat.find v :=
      lt_of_not_ge fun l => Nat.find_spec v (older (born h) l)
    exact ⟨_,Nat.find_min' v k,j,h,Classical.byContradiction
      (Nat.find_min v (show Nat.find v-1 < Nat.find v by omega)),Nat.find_spec v⟩
  rintro ⟨r,i,v⟩ z
  exact v.2.2.2 (older z i)

theorem conserved (B : ℕ) :
    ((origins B).filter (Holds B)).card + ∑ r ∈ range (B+1), (paid r).card =
    (origins B).card := by
  have h : (↑(range (B+1)) : Set ℕ).PairwiseDisjoint paid := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ s t =>
      ne (fee_unique (mem_filter.mp s).2 (mem_filter.mp t).2)
  have u : (range (B+1)).biUnion paid = (origins B).filter (fun s => ¬Holds B s) := by
    ext s
    constructor
    · intro e
      obtain ⟨r,v,p⟩ := mem_biUnion.mp e
      have a := mem_range.mp v
      have b := (mem_filter.mp p).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (b.1.trans a),b.2.1⟩,
        (retire b.2.1).mpr ⟨r,by omega,b⟩⟩
    intro e
    obtain ⟨v,p⟩ := mem_filter.mp e
    obtain ⟨r,b,d⟩ := (retire (mem_filter.mp v).2).mp p
    exact mem_biUnion.mpr ⟨r,mem_range.mpr (by omega),mem_filter.mpr
      ⟨mem_range.mpr d.1,d⟩⟩
  rw [←card_biUnion h,u]
  exact card_filter_add_card_filter_not (Holds B)

theorem seen_conserved (B : ℕ) :
    (∀ x, Seen B x → Cap B x) ↔
      (∑ r ∈ range (B+1), (paid r).card) = (origins B).card := by
  have c := conserved B
  constructor
  · intro h
    have a : ((origins B).filter (Holds B)).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro s hs
      obtain ⟨v,p⟩ := mem_filter.mp hs
      obtain ⟨i,k⟩ := mem_filter.mp v
      have := mem_range.mp i
      have w := h s (.inr (.inl ⟨by omega,k.1⟩))
      have l := p _ (.inl rfl) (link_zero.mpr w).symm
      obtain ⟨x,e⟩ := k.1
      have := e.lt
      omega
    omega
  intro h x w
  obtain ⟨s,l,v,p,j⟩ := marked w
  rcases v with a|a
  · subst s
    exact link_zero.mp p.symm
  have g : s ∈ (origins B).filter (Holds B) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),a⟩,j⟩
  have := card_pos.mpr ⟨_,g⟩
  omega

theorem all_retire :
    (∀ s, Seed s → PrimeReach s) ↔ ∀ s, Seed s → ∃ r, Fee r s := by
  constructor
  · intro f s z
    obtain ⟨B,h⟩ := reach_iff.mp (f s z)
    have t : ¬Holds B s := by
      intro v
      have := v _ (.inl rfl) (link_zero.mpr h).symm
      obtain ⟨x,e⟩ := z.1
      have := e.lt
      omega
    obtain ⟨r,_,i⟩ := (retire z).mp t
    exact ⟨r,i⟩
  intro f s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro z
    obtain ⟨r,_,_,_,k⟩ := f _ z
    unfold Holds at k
    push Not at k
    obtain ⟨t,v,e,w⟩ := k
    rcases v with a|a
    · subst t
      exact (link_zero.mp e.symm).ambient
    obtain ⟨D,p⟩ := reach_iff.mp (ih t w a)
    exact ((e.symm.mono (le_max_left r D)).carry (p.mono (le_max_right _ _))).ambient

theorem stars_only : (BinaryGoldbach ↔ ParallelogramRigidity) ↔
    ((∃ r, Fork r ∨ Seed r) → ((∃ x, Naked x) ∨ ∃ s, Seed s ∧ ∀ r, ¬Fee r s)) := by
  have a : ParallelogramRigidity ↔
      (∀ x, ¬Naked x) ∧ (∀ s, Seed s → ∃ r, Fee r s) := by
    rw [rigidity_iff_reach,reach_seed,all_retire]
  constructor
  · intro h v
    by_contra! e
    have k := no_roots.mp (h.mpr (a.mpr e))
    obtain ⟨r,u⟩ := v
    rcases u with ⟨x,y,z,_,_⟩|u
    · exact k _ ((fresh_test z.1).mp z).1
    obtain ⟨x,t⟩ := u.1
    exact k _ ((fresh_test t).mp (u.2 _ t)).1
  intro g
  rw [Absorb.bridge]
  intro v
  by_contra! k
  obtain ⟨n,p⟩ := reach_seed.mp (full.mpr k)
  obtain ⟨r,b⟩ := v
  have e : ∃ r, Fork r ∨ Seed r := by
    rcases (split r).mp b with j|j
    · exact ⟨_,.inl j⟩
    obtain ⟨s,u⟩ := cross_fee j
    exact ⟨_,.inr u.2.1⟩
  rcases g e with ⟨x,u⟩|⟨s,j,q⟩
  · exact n x u
  obtain ⟨r,b⟩ := all_retire.mp p s j
  exact q _ b

end Xinghan.StarBirth

