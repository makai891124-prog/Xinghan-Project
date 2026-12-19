import ForkShort

namespace Xinghan.ForkScale
open PrimeStep PeakDescent Hill CutRange HardCluster Finset Filter
open scoped Classical

/-- Two distinct terminal children constitute a direct obstruction at any
height. No size bound on their offsets is needed. -/
theorem terminal_unique {m n r : ℕ} (hm : 2 < m) (hn : 2 < n)
    (sm : ¬Split m) (sn : ¬Split n) (fm : Ray r m) (fn' : Ray r n) (j : JoinAt r) :
    m = n := by
  have h := fm.1
  obtain ⟨_,u,v⟩ := j _ _ ((ray_iff (by omega)).mp fm) ((ray_iff (by omega)).mp fn')
  cases u with
  | cons e _ => exact (terminal hm sm _ e).elim
  | stop =>
    cases v with
    | cons e _ => exact (terminal hn sn _ e).elim
    | stop => rfl

def Link (r m : ℕ) := 2 < m ∧ ¬Split m ∧ Ray r m ∧
  ∃ a, Rise m a ∧ r^2 ≤ (a+3)^3

noncomputable def incidences (X : ℕ) :=
  (band X ×ˢ range (2*X)).filter (fun w => Link w.1 w.2)

noncomputable def joined (X : ℕ) :=
  (incidences X).filter (fun w => JoinAt w.1)

noncomputable def clashes (X : ℕ) :=
  (incidences X).filter (fun w => ¬JoinAt w.1)

theorem joined_map {X : ℕ} {p : ℕ × ℕ} (f : p ∈ joined X) :
    p.1 ∈ failures Short X := by
  simp only [joined,incidences,mem_filter,mem_product] at f
  obtain ⟨⟨⟨b,_⟩,m,h,e,a,l,g⟩,j⟩ := f
  exact mem_filter.mpr ⟨b,fun u => (short_conflict m h l e u g).2.2.2.2 j⟩

theorem joined_inj (X : ℕ) : Set.InjOn (fun p : ℕ × ℕ => p.1) (↑(joined X) : Set (ℕ × ℕ)) := by
  rintro ⟨r,m⟩ hm ⟨s,n⟩ hn eq
  change r = s at eq
  subst s
  change (r,m) ∈ joined X at hm
  change (r,n) ∈ joined X at hn
  have u := mem_filter.mp hm
  have v := mem_filter.mp hn
  have w := mem_filter.mp u.1
  have z := mem_filter.mp v.1
  obtain ⟨lm,sm,em,_⟩ := w.2
  have j := u.2
  obtain ⟨ln,sn,en,_⟩ := z.2
  exact Prod.ext rfl (terminal_unique lm ln sm sn em en j)

/-- A bound on pairs, not just on the projection to heights. -/
theorem joined_bound (X : ℕ) : (joined X).card ≤ (failures Short X).card := by
  rw [← card_image_of_injOn (joined_inj X)]
  exact card_le_card (image_subset_iff.mpr fun _ => joined_map)

theorem joined_small (g : Typical Short) :
    CutRange.Small (fun X => (joined X).card) :=
  Small.mono g joined_bound

theorem total_bound (X : ℕ) :
    (incidences X).card ≤ (clashes X).card + (failures Short X).card := by
  have h : incidences X ⊆ clashes X ∪ joined X := by
    intro p hp
    simp only [clashes,joined,mem_union,mem_filter,hp,true_and]
    exact (Classical.em _).symm
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (joined_bound X) _))

/-- A sparse exceptional set of bare heights and, outside it,
arbitrarily many separated witnesses for every eligible pair. -/
theorem multiplicity {h : ℕ → ℕ} (g : Many h) (e : ℕ → ℕ) (he : CutRange.Small e) :
    Typical (fun r => ∀ m, Link r m → Witness m r ∧
      ∃ T : Finset ℕ, e (h r) < T.card ∧ ∀ y ∈ T,
        Ray r y ∧ Route 6 y ∧ y^3 < r^2 ∧ ¬Drain y m) := by
  refine Small.mono (g _ he) fun X => card_le_card ?_
  intro r hr
  simp only [failures,mem_filter] at hr ⊢
  refine ⟨hr.1,fun z => hr.2 ?_⟩
  rintro m ⟨hm,hs,f,a,ha,le⟩
  have b (y : ℕ) (hy : y ∈ good h r) :
      Ray r y ∧ Route 6 y ∧ y^3 < r^2 ∧ ¬Drain y m := by
    obtain ⟨v,d⟩ := mem_filter.mp hy
    obtain ⟨_,u,l⟩ := mem_filter.mp v
    exact ⟨u,d,l,short_child hm hs ha f le u d l⟩
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) z)
  obtain ⟨u,d,_,n⟩ := b y hy
  exact ⟨witness hm hs f u d n,good h r,z,b⟩

end Xinghan.ForkScale

