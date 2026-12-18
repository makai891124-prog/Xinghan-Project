import LibraryBasic
import Packed
import Mathlib.Logic.Equiv.Sum

/-! A single register must reveal the new rolling state and an actual correction
site. The reader cannot consult the old state, the sign, or the chosen branch.
The encoder sees the old state, the new sign and the target before writing. -/

open Fourth Sixth.Response Seventh.Turn Eighth.Reserve
noncomputable section
namespace Ninth.Library

variable {A B D : Op}

open Ninth.Roll

variable {X Y : Op} {K : ℕ}

/-- The expensive operation is used on prediction errors. -/
def action (X Y : Op) (q : State) (d : Bool) : Op :=
  if predict q = d then Y else X

def Combined (X Y : Op) (K : ℕ) : Prop :=
  ∃ (enc : State → Bool → Site → Fin K) (read : Fin K → State) (answer : Fin K → Site),
    ∀ q d x, read (enc q d x) = move q d ∧ x - answer (enc q d x) ∈ (action X Y q d).range

theorem library_lower (hx : 0 < count X) (hy : 0 < count Y)
    (h : Combined X Y K) : 4 * count X + 2 * count Y ≤ K := by
  classical
  obtain ⟨enc,read,answer,h⟩ := h
  let fiber (q : State) := {i : Fin K // read i = q}
  have per (q : State) :
      width (count X) (count Y) q ≤ Fintype.card (fiber q) := by
    obtain ⟨r,hr,hw⟩ := sharp (A := count X) (B := count Y) q
    let a := action X Y r q.1
    have ha : count a = width (count X) (count Y) q := by
      unfold a action
      rw [← hw]
      split <;> rfl
    have hp : 0 < count a := by
      unfold a action
      split <;> assumption
    let e := Fintype.equivFin (fiber q)
    rw [← ha, ← cover_iff hp]
    refine ⟨fun i => answer (e.symm i).val,?_⟩
    intro x
    let t : fiber q := ⟨enc r q.1 x,(h _ _ _).1.trans hr⟩
    refine ⟨e t,?_⟩
    simp only [Equiv.symm_apply_apply]
    exact (h _ _ _).2
  calc
    _ = Fintype.card (Jobs (count X) (count Y)) := (jobs_count _ _).symm
    _ = ∑ q : State, width (count X) (count Y) q := by
      rw [Fintype.card_sigma]
      simp
    _ ≤ ∑ q : State, Fintype.card (fiber q) := Finset.sum_le_sum (fun q _ => per q)
    _ = Fintype.card (Σ q, fiber q) := Fintype.card_sigma.symm
    _ = K := (Fintype.card_congr (Equiv.sigmaFiberEquiv read)).trans (Fintype.card_fin _)

theorem paired_list (hx : 0 < count X) (hy : 0 < count Y) (hyx : count Y ≤ count X) :
    ∃ a : Fin (count X) → Site,
      (∀ x, ∃ i, x - a i ∈ X.range) ∧ ∀ y, ∃ i, y - a i ∈ Y.range := by
  let : Finite (Site ⧸ X.range) := Nat.finite_of_card_ne_zero hx.ne'
  let : Finite (Site ⧸ Y.range) := Nat.finite_of_card_ne_zero hy.ne'
  obtain ⟨a,ha,hb⟩ := (Eighth.shared_library X.range Y.range (count X)).mpr (max_le le_rfl hyx)
  refine ⟨a,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := ha (QuotientAddGroup.mk' X.range x)
    exact ⟨i,QuotientAddGroup.eq_iff_sub_mem.mp hi.symm⟩
  · intro y
    obtain ⟨i,hi⟩ := hb (QuotientAddGroup.mk' Y.range y)
    exact ⟨i,QuotientAddGroup.eq_iff_sub_mem.mp hi.symm⟩

theorem per_state (hx : 0 < count X) (hy : 0 < count Y) (hyx : count Y ≤ count X)
    (q : State) :
    ∃ a : Fin (width (count X) (count Y) q) → Site,
      ∀ r d, move r d = q → ∀ x, ∃ i, x - a i ∈ (action X Y r d).range := by
  unfold width
  by_cases h : small q = true
  · rw [ite_eq_left h]
    obtain ⟨a,ha⟩ := (cover_iff hy _).mpr le_rfl
    refine ⟨a,?_⟩
    intro r d hr
    have h' := cheap_only r d (hr.symm ▸ h)
    rw [action,ite_eq_left h']
    exact ha
  · rw [ite_eq_right h]
    obtain ⟨a,ha,hb⟩ := paired_list hx hy hyx
    refine ⟨a,?_⟩
    intro r d _
    unfold action
    split <;> assumption

theorem library_upper (hy : 0 < count Y) (hyx : count Y ≤ count X)
    (hk : 4 * count X + 2 * count Y ≤ K) : Combined X Y K := by
  classical
  have hx := hy.trans_le hyx
  choose a ha using per_state hx hy hyx
  choose pick hpick using fun q d => ha (move q d) q d rfl
  rw [← jobs_count] at hk
  let T := Jobs (count X) (count Y)
  have hpos : 0 < Fintype.card T := by unfold T; rw [jobs_count]; omega
  let : Nonempty T := Fintype.card_pos_iff.mp hpos
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card T ≤ Fintype.card (Fin K) by rw [Fintype.card_fin]; exact hk)
  let s : Fin K → T := Function.invFun e
  have se (t : T) : s (e t) = t := Function.leftInverse_invFun e.injective t
  let answer : T → Site := fun v => a v.1 v.2
  refine ⟨fun q d x => e ⟨move q d,pick q d x⟩,fun i => (s i).1,
    fun i => answer (s i),?_⟩
  intro q d x
  simp only [se]
  exact ⟨trivial,hpick q d x⟩

theorem rolling_iff (hy : 0 < count Y) (hyx : count Y ≤ count X) (K : ℕ) :
    Combined X Y K ↔ 4 * count X + 2 * count Y ≤ K :=
  ⟨library_lower (hy.trans_le hyx) hy,library_upper hy hyx⟩

end Ninth.Library
