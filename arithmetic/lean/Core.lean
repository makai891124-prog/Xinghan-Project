import Basin
namespace Xinghan.Surgery
open CutRange HardCluster Filter Finset
open scoped Classical

/-- Almost every common source can be required to be live itself. -/
theorem common_source {P : ℕ → Prop} (e : Expand P) (p : ManyParents P)
    {x y : ℕ} (h : Live P x) (g : Live P y) :
    Typical (fun z => Live P z ∧ Drop P z x ∧ Drop P z y) :=
  (good_typical e p).and (Typical.and h g)

theorem live_path {P : ℕ → Prop} {x y : ℕ} (d : Drop P x y)
    (h : Live P x) : Live P y := by
  induction d with
  | stop => exact h
  | step f _ ih =>
    apply ih
    by_contra n
    exact bad_up P _ _ f n h

private theorem hasPoint {V : ℕ → Prop} {Z : ℕ} (h : 0 < mass V Z) :
    ∃ z, z ∈ band Z ∧ V z := by
  unfold mass at h
  obtain ⟨z,hz⟩ := card_pos.mp h
  exact ⟨z,mem_filter.mp hz⟩

theorem same_component {P : ℕ → Prop} (e : Expand P) (p : ManyParents P)
    {x y : ℕ} (h : Live P x) (g : Live P y) (M : ℕ) :
    ∃ z, M ≤ z ∧ Live P z ∧ Drop P z x ∧ Drop P z y := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (common_source e p h g 0)
  let Z := N + M + 1
  let V := fun z => Live P z ∧ Drop P z x ∧ Drop P z y
  have u : (failures V Z).card * (Nat.log 2 Z)^0 < Z :=
    hN Z (by dsimp [Z]; omega)
  rw [pow_zero,mul_one] at u
  have hm := count_all V Z
  have hpos : 0 < mass V Z := by omega
  obtain ⟨z,b,v⟩ := hasPoint hpos
  have := (mem_Ico.mp b).1
  exact ⟨z,by dsimp [Z] at *; omega,v⟩

end Xinghan.Surgery

#print axioms Xinghan.Surgery.same_component
