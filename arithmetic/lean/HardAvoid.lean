import HardMulti

namespace Xinghan.HardCluster
open PrimeStep PeakDescent CutRange Finset Filter
open scoped Classical

noncomputable def failures (P : ℕ → Prop) (X : ℕ) := (band X).filter fun r => ¬ P r

def Typical (P : ℕ → Prop) : Prop := Small (fun X => (failures P X).card)

theorem Typical.and {P Q : ℕ → Prop} (h : Typical P) (e : Typical Q) :
    Typical (fun r => P r ∧ Q r) := by
  refine (Small.add h e).mono fun X => ?_
  apply le_trans _ (card_union_le (failures P X) (failures Q X))
  apply card_le_card
  intro r hr
  simp only [failures,mem_filter] at hr
  obtain ⟨b,g⟩ := hr
  rw [mem_union]
  by_cases f : P r
  · exact .inr (mem_filter.mpr ⟨b,fun j => g ⟨f,j⟩⟩)
  · exact .inl (mem_filter.mpr ⟨b,f⟩)

noncomputable def chosen (P : ℕ → Prop) (X m : ℕ) := (peaks X m).filter P

def Frequent (P : ℕ → Prop) (X a m : ℕ) : Prop :=
  X ≤ 4 * ((chosen P X m).card * weight X a)

theorem avoid {P : ℕ → Prop} (h : Typical P) (a : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ m, Rich X a m → Frequent P X a m := by
  filter_upwards [small_mul (Small.add h (small_double h)) 4 a] with X hx
  intro m hr
  have hs : peaks X m ⊆ chosen P X m ∪ (failures P X ∪ failures P (2*X)) := by
    intro r er
    refine mem_union.mpr ?_
    by_cases p : P r
    · exact .inl (mem_filter.mpr ⟨er,p⟩)
    obtain ⟨lb,ub⟩ := mem_Ico.mp (mem_filter.mp er).1
    refine .inr (mem_union.mpr ?_)
    rcases lt_or_ge r (2*X) with g|g
    · exact .inl (mem_filter.mpr ⟨mem_Ico.mpr ⟨lb,g⟩,p⟩)
    · exact .inr (mem_filter.mpr ⟨mem_Ico.mpr ⟨g,by omega⟩,p⟩)
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have hw := Nat.mul_le_mul_right (weight X a) hc
  rw [add_mul] at hw
  unfold Rich at hr
  unfold Frequent
  omega

theorem robust (hc : Clusters) (hp : ∀ k, Plenty k) (s : ℕ) :
    ∃ C a : ℕ, 0 < C ∧ ∀ P, Typical P →
      ∀ᶠ X : ℕ in atTop, ∀ d : ℕ → ℕ, (∀ z < s, 0 < d z ∧ C*d z ≤ X) →
        ∃ t : ℕ, 0 < t ∧ t ≤ C ∧ ∀ z < s, Frequent P X a (t*d z) := by
  obtain ⟨C,a,hc₀,f⟩ := uniform_packet hc hp s
  refine ⟨C,a,hc₀,fun P h => ?_⟩
  filter_upwards [f,avoid h a] with X g e
  intro d hd
  obtain ⟨t,ht,hu,u⟩ := g d hd
  exact ⟨t,ht,hu,fun z hz => e _ (u z hz)⟩

theorem frequent_path {P : ℕ → Prop} {X a m : ℕ} (hx : 0 < X)
    (h : Frequent P X a m) :
    ∃ r, X ≤ r ∧ r < 3*X ∧ Ray r m ∧ Route 6 r ∧ P r := by
  have hn : 0 < (chosen P X m).card := by
    by_contra! hc
    unfold Frequent at h
    rw [Nat.eq_zero_of_le_zero hc,zero_mul,mul_zero] at h
    omega
  obtain ⟨r,hr⟩ := card_pos.mp hn
  obtain ⟨hpe,hp⟩ := mem_filter.mp hr
  obtain ⟨b,e,g⟩ := mem_filter.mp hpe
  exact ⟨r,(mem_Ico.mp b).1,(mem_Ico.mp b).2,e,g,hp⟩

theorem no_dense_thin {m : ℕ} (hm : Thin m) (a : ℕ) :
    ∀ᶠ X : ℕ in atTop, ¬ Rich X a m := by
  filter_upwards [small_mul (Small.add hm (small_double hm)) 2 a] with X hx
  intro h
  have hs : peaks X m ⊆ shifts m X ∪ shifts m (2*X) := by
    intro r hr
    obtain ⟨b,e,_⟩ := mem_filter.mp hr
    obtain ⟨lb,ub⟩ := mem_Ico.mp b
    rw [mem_union]
    rcases lt_or_ge r (2*X) with g|g
    · exact .inl (mem_filter.mpr ⟨mem_Ico.mpr ⟨lb,g⟩,e⟩)
    · exact .inr (mem_filter.mpr ⟨mem_Ico.mpr ⟨g,by omega⟩,e⟩)
  exact hx.not_ge (h.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ ((card_le_card hs).trans (card_union_le _ _)))))

/-- For a fixed list one multiplier works for arbitrarily high peaks,
and still works after removal of any prescribed typicality exception. -/
theorem recurrent (hc : Clusters) (hp : ∀ k, Plenty k) (s : ℕ) :
    ∃ C a : ℕ, 0 < C ∧ ∀ d : ℕ → ℕ, (∀ z < s, 0 < d z) →
      ∃ t : ℕ, 0 < t ∧ t ≤ C ∧
        (∀ z < s, ¬ Thin (t*d z) ∧ PrimeReach (t*d z)) ∧
        ∀ P, Typical P → ∃ᶠ X : ℕ in atTop, ∀ z < s, Frequent P X a (t*d z) := by
  obtain ⟨C,a,hc₀,f⟩ := uniform_packet hc hp s
  refine ⟨C,a,hc₀,fun d hd => ?_⟩
  have u : ∃ t : ℕ, 0 < t ∧ t ≤ C ∧
      ∃ᶠ X : ℕ in atTop, ∀ z < s, Rich X a (t*d z) := by
    by_contra! he
    have m : ∀ᶠ X : ℕ in atTop, ∀ t ∈ Icc 1 C,
        ¬∀ z < s, Rich X a (t*d z) := by
      apply (eventually_all_finset _).mpr
      intro t ht
      obtain ⟨l,h⟩ := mem_Icc.mp ht
      exact (he t l h).mono (by
        rintro X ⟨z,hz,h⟩ f
        exact h (f z hz))
    have n : ∀ᶠ X : ℕ in atTop, ∀ z ∈ range s, C*d z ≤ X := by
      exact (eventually_all_finset _).mpr (fun z _ => eventually_ge_atTop _)
    obtain ⟨X,hx,h1,h2⟩ := (f.and (m.and n)).exists
    obtain ⟨t,l,b,k⟩ := hx d (fun z hz => ⟨hd z hz,h2 z (mem_range.mpr hz)⟩)
    exact h1 t (mem_Icc.mpr ⟨l,b⟩) k
  obtain ⟨t,ht,hu,h⟩ := u
  refine ⟨t,ht,hu,fun z hz => ?_,fun P e => ?_⟩
  · have h₀ : ¬Thin (t*d z) := fun v => (not_frequently.mpr (no_dense_thin v a))
        (h.mono (fun _ g => g z hz))
    exact ⟨h₀,by_contra fun n => h₀ (thin_of_unreached hp n)⟩
  · exact (h.and_eventually (avoid e a)).mono (fun _ y z hz => y.2 _ (y.1 z hz))

end Xinghan.HardCluster
