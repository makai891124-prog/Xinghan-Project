import Playback

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {I R D : Type} [Fintype R]


lemma phase_unit : ∀ x, phase x = 0 ∨ phase x = 1 ∨ phase x = -1 := by decide
lemma phase_neg : ∀ x, phase (-x) = -phase x := by decide

lemma visibility_unit (A : R → I → Digit) (l : List I) (y : R → Digit) :
    visibility A l y = 0 ∨ visibility A l y = 1 ∨ visibility A l y = -1 := by
  induction l with
  | nil => right; left; rfl
  | cons i l ih =>
    change phase _ * visibility A l y = 0 ∨ phase _ * visibility A l y = 1 ∨
      phase _ * visibility A l y = -1
    rcases phase_unit (dot y (column A i)) with h|h|h <;>
      rcases ih with ih|ih|ih <;> simp [h,ih]

lemma reversal (A : R → I → Digit) (l : List I) (y : R → Digit) :
    visibility A l (-y) = if evenSlots l then visibility A l y else -visibility A l y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have he : dot (-y) (column A i) = -dot y (column A i) := by
      simp [dot,Finset.sum_neg_distrib]
    have f (t : R → Digit) : visibility A (i :: l) t =
      phase (dot t (column A i)) * visibility A l t := rfl
    rw [f,f,ih,he,phase_neg,evenSlots]
    cases evenSlots l <;> simp

/-- It suffices to have a unique projective reading which detects every
    selected column. No assumption is made about the number of rows. -/
theorem unique_dual (A : R → I → Digit) (l : List I) (ev : evenSlots l = true)
    (y : R → Digit) (distinct : y ≠ -y) (sees : visibility A l y ≠ 0)
    (only : ∀ t, visibility A l t ≠ 0 → t = y ∨ t = -y) :
    ¬ (3 : ℤ) ∣ dualTotal A l := by
  have h : dualTotal A l = visibility A l y + visibility A l y := by
    unfold dualTotal
    have e : (∑ v ∈ ({y,-y} : Finset (R → Digit)), visibility A l v) =
        ∑ v, visibility A l v := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ hn
      by_contra ne
      exact hn (by simpa using only t ne)
    rw [← e,Finset.sum_pair distinct,reversal,ev,ite_eq_left rfl]
  rw [h]
  rcases (visibility_unit A l y).resolve_left sees with h|h <;> rw [h] <;> decide

variable [Fintype I]

/-- No 2r size limit in this criterion. An arbitrary number of steps may
    participate and every omitted sign keeps its initial live value. -/
theorem dual_prescribe (A : R → I → Digit) {l : List I} (nd : l.Nodup)
    (ev : evenSlots l = true) (nz : ¬ (3 : ℤ) ∣ dualTotal A l)
    (c : R → Digit) {s : I → Digit} (hs : Live s) :
    ∃ t, Live t ∧ resultVec A t = c ∧ ∀ i, i ∉ l → t i = s i := by
  let u := fun i => if i ∈ l then 0 else s i
  have hu (i : I) : u i = 0 ↔ i ∈ l := by
    by_cases h : i ∈ l <;> simp [u,h,hs i]
  obtain ⟨t,ht,hc,hf⟩ := frozen_recover A l nd u hu c (all_echoes A l ev nz _)
  exact ⟨t,ht,hc,fun i hi => (hf i hi).trans (ite_eq_right hi)⟩

variable [Fintype D] {G : Hypermap D} {b : D → Bool} {u : D → Digit}

theorem dual_colour (hp : G.Planar) (hc : G.Connected) (h : G.PlainCubic)
    (hb : Pins G b) (hu : Flux G b u) (root : D) (p : R → D)
    (all : ∀ x, b x = true → G.cface root x ∨ ∃ y, G.cface (p y) x)
    {j : D → I} (hj : Grouped G u j) {l : List I} (nd : l.Nodup)
    (ev : evenSlots l = true)
    (nz : ¬ (3 : ℤ) ∣ dualTotal (fun y => matrix G u j (p y)) l) :
    G.FourColorable := by
  have hs : Live (fun _ : I => 1) := fun _ => (show (1 : Digit) ≠ 0 by decide)
  obtain ⟨s,hs0,he,_⟩ := dual_prescribe _ nd ev nz 0 hs
  have hf := vary_flux hu hj hs0
  apply colour_pins hp h hb hf
  apply leave_one hp hc h hb hf root (r := (Finset.univ : Finset R).toList.map p)
  · intro x hx
    rcases all x hx with e|⟨y,hy⟩
    · exact Or.inl e
    · exact Or.inr ⟨p y,List.mem_map.mpr
        ⟨y,Finset.mem_toList.mpr (Finset.mem_univ y),rfl⟩,hy⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    rw [read_matrix]
    exact congrFun he y

end Xinghan.Plane
