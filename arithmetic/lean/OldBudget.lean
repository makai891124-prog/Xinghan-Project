import FirstSeed
namespace Xinghan.StarBirth
open PrimeStep PeakDescent Orbit Absorb Relay Finset
open scoped Classical
variable {x y z u v a b i j q p d r t s m n k B D : ℕ}

/-- Compare only children carrying an older edge, together with zero. -/
def OldCross (r : ℕ) := ∃ x y, Fall r x ∧ Fall r y ∧
  Seen (r-1) x ∧ Seen (r-1) y ∧ ¬Link (r-1) x y

def Fork (r : ℕ) := ∃ x y, Fresh r x ∧ Fall r y ∧ x ≠ y

def Mark (s : ℕ) := s = 0 ∨ Seed s

def Holds (B s : ℕ) := ∀ t, Mark t → Link B s t → s ≤ t

def Fee (r s : ℕ) := s < r ∧ Seed s ∧ Holds (r-1) s ∧ ¬ Holds r s

theorem older (h : Holds B s) (v : D ≤ B) : Holds D s :=
  fun t g k => h t g (k.mono v)

theorem marked (h : Seen B x) :
    ∃ s ≤ B, Mark s ∧ Link B x s ∧ Holds B s := by
  have a : ∃ s, Mark s ∧ Link B x s := by
    rcases reduce_seen h with p | ⟨s,_,p,q⟩
    · exact ⟨0,.inl rfl,(link_zero.mpr p).symm⟩
    exact ⟨s,.inr p,q⟩
  have i := Nat.find_spec a
  have z : Nat.find a ≤ B := by
    rcases reduce_seen h with p | ⟨s,l,p,q⟩
    · exact (Nat.find_min' a (m:=0) ⟨.inl rfl,(link_zero.mpr p).symm⟩).trans (by omega)
    exact (Nat.find_min' a ⟨.inr p,q⟩).trans l
  exact ⟨_,z,i.1,i.2,fun t g k => Nat.find_min' a ⟨g,i.2.trans k⟩⟩

theorem gone (a : Fall r x) (b : Fall r y)
    (h : Mark s) (l : s ≤ r-1) (j : Link (r-1) x s) (w : Holds (r-1) s)
    (v : Mark t) (k : Link (r-1) y t) (u : t < s) : Fee r s := by
  have e := a.lt
  have p : Link r x y := .down b le_rfl (.up a le_rfl .stop)
  have g : Link r s t := (j.symm.mono (by omega)).trans (p.trans (k.mono (by omega)))
  exact ⟨by omega,h.resolve_left (by omega),w,fun z => u.not_ge (z t v g)⟩

theorem cross_fee (d : OldCross r) : ∃ s, Fee r s := by
  obtain ⟨x,y,a,b,h,g,t⟩ := d
  obtain ⟨s,l,c,k,w⟩ := marked h
  obtain ⟨u,z,e,j,v⟩ := marked g
  rcases lt_trichotomy s u with f|f|f
  · exact ⟨u,gone b a e z j v c k f⟩
  · subst u
    exact (t (k.trans j.symm)).elim
  exact ⟨s,gone a b c l k w e j f⟩

theorem pick_child (h : Mark s) (i : s < r) (a : Link r s t)
    (n : ¬Link (r-1) s t) : ∃ x, Fall r x ∧ Link (r-1) s x ∧ Seen (r-1) x := by
  have q : Touch r s := Classical.byContradiction fun f => n (fixed i a f)
  obtain ⟨x,e,p⟩ := q
  refine ⟨x,e,p,?_⟩
  by_contra k
  have u := alone k p.symm
  subst x
  rcases h with z|z
  · exact k (.inl z)
  exact k (.inr (.inl ⟨by omega,z.1⟩))

theorem fee_cross (d : Fee r s) : OldCross r := by
  obtain ⟨l,h,p,k⟩ := d
  unfold Holds at k
  push_neg at k
  obtain ⟨t,v,e,w⟩ := k
  have u : ¬Link (r-1) s t := fun a => w.not_ge (p t v a)
  obtain ⟨x,a,q,j⟩ := pick_child (.inr h) l e u
  obtain ⟨y,b,z,g⟩ := pick_child v (w.trans l) e.symm (fun f => u f.symm)
  exact ⟨_,_,a,b,j,g,fun f => u (q.trans (f.trans z.symm))⟩

theorem fee_unique (a : Fee r s) (b : Fee t s) : r = t := by
  rcases lt_trichotomy r t with h|h|h
  · exact (a.2.2.2 (older b.2.2.1 (by omega))).elim
  · exact h
  exact (b.2.2.2 (older a.2.2.1 (by omega))).elim

noncomputable def paid (r : ℕ) := (range r).filter (Fee r)
noncomputable def origins (B : ℕ) := (range (B+1)).filter Seed

theorem fee_budget (B : ℕ) :
    (∑ r ∈ range (B+1), (paid r).card) ≤ (origins B).card := by
  have h : (↑(range (B+1)) : Set ℕ).PairwiseDisjoint paid := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ s t =>
      ne (fee_unique (mem_filter.mp s).2 (mem_filter.mp t).2)
  rw [← card_biUnion h]
  apply card_le_card
  intro s z
  obtain ⟨r,u,v⟩ := mem_biUnion.mp z
  have b := (mem_filter.mp v).2
  exact mem_filter.mpr ⟨mem_range.mpr (b.1.trans (mem_range.mp u)),b.2.1⟩

theorem old_budget (B : ℕ) :
    ((range (B+1)).filter OldCross).card ≤ (origins B).card := by
  refine le_trans ?_ (fee_budget B)
  simp only [card_eq_sum_ones (s := (range (B+1)).filter OldCross),sum_filter]
  apply sum_le_sum
  intro r _
  split
  · rename_i h
    obtain ⟨s,t⟩ := cross_fee h
    exact card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr t.1,t⟩⟩
  omega

theorem split (r : ℕ) : Merge r ↔ Fork r ∨ OldCross r := by
  constructor
  · rintro ⟨x,y,a,b,t⟩
    have k : x ≠ y := by rintro rfl; exact t .stop
    by_cases h : Seen (r-1) x
    · by_cases g : Seen (r-1) y
      · exact .inr ⟨_,_,a,b,h,g,t⟩
      exact .inl ⟨_,_,⟨b,g⟩,a,k.symm⟩
    exact .inl ⟨_,_,⟨a,h⟩,b,k⟩
  rintro (⟨_,_,a,b,t⟩|⟨_,_,a,b,_,_,t⟩)
  · exact (fresh_break a b t).1
  exact ⟨_,_,a,b,t⟩

theorem seal_bridge : (BinaryGoldbach ↔ ParallelogramRigidity) ↔
    ((∀ x, ¬Naked x) → (∀ s, Seed s → PrimeReach s) →
      ∀ r, ¬ Fork r ∧ ¬ OldCross r) := by
  rw [Absorb.bridge]
  constructor
  · intro u a b r
    have e : ¬Merge r := by
      intro h
      obtain ⟨m,v⟩ := u ⟨r,h⟩
      exact full.mp (reach_seed.mpr ⟨a,b⟩) m v
    exact not_or.mp (fun z => e ((split r).mpr z))
  intro u v
  by_contra! h
  obtain ⟨a,b⟩ := reach_seed.mp (full.mpr h)
  obtain ⟨r,k⟩ := v
  exact not_or.mpr (u a b r) ((split r).mp k)

end Xinghan.StarBirth

