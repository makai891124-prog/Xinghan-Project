import CutShifts

namespace Xinghan.HardCluster
open PrimeStep PeakDescent CutRange Finset Filter
open scoped Classical

def weight (X a : ℕ) := (Nat.log 2 X)^a

theorem small_mul {f : ℕ → ℕ} (h : Small f) (c a : ℕ) :
    ∀ᶠ X : ℕ in atTop, c * (f X * weight X a) < X := by
  filter_upwards [h (a+1),eventually_ge_atTop (2^c:ℕ)] with X hx hx'
  have hlog : c ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) hx'
  rw [pow_succ, ← mul_assoc] at hx
  rw [mul_comm c]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hlog) hx

theorem small_double {f : ℕ → ℕ} (h : Small f) :
    Small (fun X => f (2*X)) := by
  intro a
  have lim : Tendsto (fun X : ℕ => 2*X) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun X => by simp; omega) tendsto_id
  filter_upwards [lim.eventually (small_mul h 2 a)] with X hx
  have hl := Nat.log_mono_right (b:=2) (show X ≤ 2*X by omega)
  have hw := Nat.mul_le_mul_left (f (2*X)) (Nat.pow_le_pow_left hl a)
  unfold weight at hx
  omega

noncomputable def weakCenters (X : ℕ) :=
  exceptions X ∪ exceptions (2*X)

theorem weak_small (h : ∀ k, Plenty k) :
    Small (fun X => (weakCenters X).card) :=
  ((six h).add (small_double (six h))).mono fun _ => card_union_le _ _

noncomputable def joint (X d : ℕ) (T : Finset ℕ) :=
  (band X).filter fun n => ∀ i ∈ T, (n + 2*i*d).Prime

/-- Quantitative clusters for translated linear forms. No graph assumption
occurs in this particular input. The shift set is allowed to vary with X. -/
def Clusters : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ h q a : ℕ, k ≤ h ∧ 0 < q ∧
  ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 0 < d → ∀ S : Finset ℕ, S.card = h →
    (∀ i ∈ S, q ∣ i) → (∀ i ∈ S, 2*i*d ≤ X) →
    ∃ T ⊆ S, T.card = k ∧ X ≤ (joint X d T).card * weight X a

noncomputable def peaks (X m : ℕ) := (Ico X (3*X)).filter fun r =>
  Ray r m ∧ Route 6 r

def Rich (X a m : ℕ) : Prop := X ≤ 2 * ((peaks X m).card * weight X a)

def Ladder (X a d : ℕ) (T : Finset ℕ) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i < j → Rich X a ((j-i)*d)

theorem remap {X d i j n : ℕ} {T : Finset ℕ}
    (hn : n ∈ joint X d T) (hi : i ∈ T) (hj : j ∈ T) (hij : i < j)
    (hd : 2*j*d ≤ X) (hx : 3 ≤ X) :
    n+(i+j)*d ∈ peaks X ((j-i)*d) ∪ weakCenters X := by
  obtain ⟨b,h⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Ico.mp b
  have g : i*d ≤ j*d := Nat.mul_le_mul_right d hij.le
  have hv : X ≤ n+(i+j)*d ∧ n+(i+j)*d < 3*X := by
    rw [add_mul]
    rw [mul_assoc] at hd
    omega
  have e : Ray (n+(i+j)*d) ((j-i)*d) := by
    have h₁ := h i hi
    have h₂ := h j hj
    rw [add_mul,Nat.sub_mul]
    rw [mul_assoc] at h₁ h₂
    exact ⟨by omega,by convert h₂ using 1; omega,by convert h₁ using 1; omega⟩
  by_cases gr : Route 6 (n+(i+j)*d)
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_Ico.mpr hv,e,gr⟩))
  refine mem_union.mpr (.inr (mem_union.mpr ?_))
  rcases lt_or_ge (n+(i+j)*d) (2*X) with t | t
  · exact .inl (mem_filter.mpr ⟨mem_Ico.mpr ⟨hv.1,t⟩,gr⟩)
  · exact .inr (mem_filter.mpr ⟨mem_Ico.mpr ⟨t,by omega⟩,gr⟩)

theorem ladder_of_joint {X a d : ℕ} {T : Finset ℕ} (hx : 3 ≤ X)
    (hd : ∀ i ∈ T, 2*i*d ≤ X)
    (hw : 2 * ((weakCenters X).card * weight X a) < X)
    (h : X ≤ (joint X d T).card * weight X a) : Ladder X a d T := by
  intro i hi j hj hij
  have hsub : (joint X d T).image (· + (i+j)*d) ⊆
      peaks X ((j-i)*d) ∪ weakCenters X := by
    intro r hr
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hr
    exact remap hn hi hj hij (hd j hj) hx
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_image_of_injective _ (show Function.Injective (· + (i+j)*d) from
    fun _ _ h => Nat.add_right_cancel h)] at hu
  have hc := h.trans (Nat.mul_le_mul_right _ hu)
  rw [add_mul] at hc
  unfold Rich
  omega

theorem rich_mono {X a b m : ℕ} (hr : Rich X a m) (hab : a ≤ b) (hx : 2 ≤ X) :
    Rich X b m := by
  have hlog : 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) (by simpa)
  exact le_trans hr (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hlog hab)))

theorem rich_path {X a m : ℕ} (hx : 0 < X) (h : Rich X a m) :
    ∃ r, X ≤ r ∧ r < 3*X ∧ Ray r m ∧ Route 6 r := by
  have hn : 0 < (peaks X m).card := by
    by_contra! hc
    unfold Rich at h
    rw [Nat.eq_zero_of_le_zero hc,zero_mul,mul_zero] at h
    omega
  obtain ⟨r,hr⟩ := card_pos.mp hn
  obtain ⟨b,e⟩ := mem_filter.mp hr
  exact ⟨r,(mem_Ico.mp b).1,(mem_Ico.mp b).2,e⟩

theorem rich_cap {X a m : ℕ} (hx : 0 < X) (h : Rich X a m) : Cap (3*X) m := by
  obtain ⟨r,_,hR,e,g⟩ := rich_path hx h
  exact Cap.down ((ray_iff (by have := e.1; omega)).mp e) hR.le (g.ground.cap hR.le)

end Xinghan.HardCluster
