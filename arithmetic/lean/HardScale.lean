import HardAvoid

namespace Xinghan.HardCluster
open PrimeStep PeakDescent CutRange Finset Filter
open scoped Classical

theorem outside {R X a m : ℕ} {S : Finset ℕ} (c : Cut R S)
    (hx : 0 < X) (hz : 3*X ≤ R) (h : Rich X a m) : m ∉ S := by
  obtain ⟨r,_,hu,e,g⟩ := rich_path hx h
  have hr := hu.trans_le hz
  intro hm
  have b := (c.closed r hr m e).mpr hm
  have z := (c.follow hr g.ground).mp b
  have := (c.inside 0 z).1
  omega

/-- Below a peak no closed colour class disjoint from zero can contain
all pair differences of the selected dilation packet. -/
theorem difference_free (hc : Clusters) (hp : ∀ k, Plenty k) :
    ∃ h q : ℕ, 2 ≤ h ∧ 0 < q ∧
      ∀ᶠ X : ℕ in atTop, ∀ (R : ℕ) (S : Finset ℕ), 3*X ≤ R → Cut R S →
      ∀ A : Finset ℕ, A.card = h → (∀ i ∈ A, q ∣ i) → (∀ i ∈ A, 2*i ≤ X) →
      ∃ i ∈ A, ∃ j ∈ A, i < j ∧ j-i ∉ S := by
  obtain ⟨h,q,a,hh,hq,g⟩ := simultaneous hc hp 2 1 le_rfl
  refine ⟨h,q,hh,hq,?_⟩
  filter_upwards [g,eventually_gt_atTop 0] with X f hx
  intro R S hR c A hA hm hv
  obtain ⟨T,hT,ht,l⟩ := f (fun _ => 1) (by simp) A hA hm (fun i hi _ _ => by simpa using hv i hi)
  obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp ht
  subst T
  have b (x y : ℕ) (hx' : x ∈ ({i,j} : Finset ℕ)) (hy' : y ∈ ({i,j} : Finset ℕ))
      (e : x < y) : y-x ∉ S := by
    apply outside (a:=a) c hx hR
    simpa using l 0 (by decide) x hx' y hy' e
  have hi : i ∈ A := hT (by simp)
  have hj : j ∈ A := hT (by simp)
  rcases lt_or_gt_of_ne ne with u|u
  · exact ⟨i,hi,j,hj,u,b _ _ (by simp) (by simp) u⟩
  · exact ⟨j,hj,i,hi,u,b _ _ (by simp) (by simp) u⟩

/-- In particular, any least inaccessible vertex is isolated in scale:
a bounded simultaneous dilation makes every member of an arbitrary list
of inaccessible vertices accessible, with many competing peaks if still unsplit. -/
theorem displaced (hc : Clusters) (hp : ∀ k, Plenty k) (s : ℕ) (hs : 0 < s) :
    ∃ C : ℕ, ∀ d : ℕ → ℕ, (∀ z < s, ¬PrimeReach (d z)) →
      ∃ t : ℕ, 2 ≤ t ∧ t ≤ C ∧ ∀ z < s,
        PrimeReach (t*d z) ∧ ¬ Thin (t*d z) ∧
        (Split (t*d z) ∨ ¬Small (fun X => (clashes (t*d z) X).card)) := by
  obtain ⟨C,_,_,f⟩ := recurrent hc hp s
  refine ⟨C,fun d hd => ?_⟩
  have h (z : ℕ) (hz : z < s) : 2 < d z :=
    lt_of_not_ge fun e => hd z hz (.root _ e)
  obtain ⟨t,ht,hu,m,_⟩ := f d (fun z hz => by have := h z hz; omega)
  have hv : 2 ≤ t := by
    by_contra! hl
    have : t = 1 := by omega
    apply hd 0 hs
    simpa [this] using (m 0 hs).2
  refine ⟨t,hv,hu,fun z hz => ⟨(m z hz).2,(m z hz).1,?_⟩⟩
  by_cases e : Split (t*d z)
  · exact .inl e
  · exact .inr (many_clashes hp ((h z hz).trans_le (Nat.le_mul_of_pos_left _ ht))
      e (m z hz).1)

def SieveFloor (n : ℕ) := ∀ w, allowed n w → 2 ≤ energy n (activeRows n 3) w

/-- A quantitative form of the bridge to the window estimate. The window
argument is at the peak and twice its level, not at the input vertex. -/
theorem joint_peak (hc : Clusters) (hp : ∀ k, Plenty k)
    (h₂ : Typical (fun r => SieveFloor (2*r))) (h₄ : Typical (fun r => SieveFloor (4*r)))
    (s : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ d : ℕ → ℕ,
      (∀ z < s, 0 < d z ∧ C*d z ≤ X) →
      ∃ t : ℕ, 0 < t ∧ t ≤ C ∧ ∀ z < s,
      ∃ r, X ≤ r ∧ r < 3*X ∧ Ray r (t*d z) ∧ Route 6 r ∧
        SieveFloor (2*r) ∧ SieveFloor (4*r) := by
  obtain ⟨C,a,hc₀,f⟩ := robust hc hp s
  refine ⟨C,hc₀,?_⟩
  filter_upwards [f _ (h₂.and h₄), eventually_gt_atTop 0] with X g hx
  intro d hd
  obtain ⟨t,ht,hu,v⟩ := g d hd
  exact ⟨t,ht,hu,fun z hz => frequent_path hx (v z hz)⟩

end Xinghan.HardCluster
