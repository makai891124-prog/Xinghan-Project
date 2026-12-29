import Coherence

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {R I : Type} [Fintype R]


def visiblePart (A : R → I → Digit) (l : List I) (a : R → Digit) : List I :=
  l.filter fun i => decide (dot a (column A i) ≠ 0)

/-- A split assigns each switch to exactly one of two readings, and their
    sum agrees with the original reading. Only the selected places matter. -/
def Pieces (A : R → I → Digit) (l : List I) (y a b : R → Digit) : Prop :=
  a + b = y ∧ ∀ i ∈ l, dot a (column A i) = 0 ∨ dot b (column A i) = 0

def EvenPieces (A : R → I → Digit) (l : List I) (y : R → Digit) : Prop :=
  ∀ a b, Pieces A l y a b → evenSlots (visiblePart A l a) = true

lemma digit_split : ∀ y t : Digit, y ≠ 0 → t ≠ 0 → t-y = 0 ∨ -t-y = 0 := by decide
lemma digit_join : ∀ a b : Digit, a+b ≠ 0 → a = 0 ∨ b = 0 → b-a ≠ 0 := by decide
lemma digit_disagree : ∀ a b : Digit, a+b ≠ b-a ↔ a ≠ 0 := by decide
lemma digit_ternary : ∀ y t : Digit, (t-y) + (-t-y) = y := by decide

lemma probes_sub (y z x : R → Digit) : dot (y-z) x = dot y x - dot z x := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

lemma probes_neg (y x : R → Digit) : dot (-y) x = -dot y x := by
  simp [dot, Finset.sum_neg_distrib]

theorem parity_reform (A : R → I → Digit) (l : List I) (y : R → Digit)
    (hy : visibility A l y ≠ 0) :
    EvenPieces A l y ↔
    ∀ z, visibility A l z ≠ 0 → evenSlots (disagreements A l y z) = true := by
  constructor
  · intro hp z hz
    have he : Pieces A l y (z-y) (-z-y) := by
      refine ⟨funext (fun i => digit_ternary (y i) (z i)),fun i hi => ?_⟩
      rw [probes_sub, probes_sub, probes_neg]
      exact digit_split _ _ ((seen_iff _ _ _).mp hy i hi) ((seen_iff _ _ _).mp hz i hi)
    have hf : disagreements A l y z = visiblePart A l (z-y) := by
      unfold disagreements visiblePart
      congr 1
      funext i
      rw [probes_sub]
      simp [sub_eq_zero, ne_comm]
    rw [hf]
    exact hp _ _ he
  · intro hp a b hs
    have hv : visibility A l (b-a) ≠ 0 := by
      rw [seen_iff]
      intro i hi
      have hy' := (seen_iff _ _ _).mp hy i hi
      rw [← hs.1,dot_add_left] at hy'
      rw [probes_sub]
      exact digit_join _ _ hy' (hs.2 _ hi)
    have hf : disagreements A l y (b-a) = visiblePart A l a := by
      unfold disagreements visiblePart
      congr 1
      funext i
      rw [← hs.1,dot_add_left,probes_sub]
      simp only [digit_disagree]
    rw [← hf]
    exact hp _ hv

theorem parity_total (A : R → I → Digit) (l : List I) (y : R → Digit)
    (hy : visibility A l y ≠ 0) (hp : EvenPieces A l y) :
    dualTotal A l ≠ 0 ∧ evenSlots l = true := by
  refine ⟨coherent_total _ _ _ hy ((parity_reform _ _ _ hy).mp hp),?_⟩
  have h := hp y 0 ⟨add_zero _,fun _ _ => Or.inr (by simp [dot])⟩
  have e : visiblePart A l y = l := by
    apply List.filter_eq_self.mpr
    intro i hi
    exact decide_eq_true ((seen_iff _ _ _).mp hy i hi)
  rwa [e] at h

variable [Fintype I]

theorem parity_balance (A : R → I → Digit) {l : List I} (nd : l.Nodup)
    (cl : ClosedSupport A l) (y : R → Digit) (hy : visibility A l y ≠ 0)
    (hp : EvenPieces A l y) {s : I → Digit} (hs : Live s) :
    ∃ t, Live t ∧ resultVec A t = 0 ∧ ∀ i, i ∉ l → t i = s i := by
  obtain ⟨nz,ev⟩ := parity_total _ _ _ hy hp
  exact closed_balance _ nd ev cl nz hs

end Xinghan.Plane
