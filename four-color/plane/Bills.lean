import Offsets

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {R I : Type} {p q r : I → Digit} {a b : Digit}


abbrev Payoffs := Digit × Digit × Digit

def threeOffsets (t : Payoffs) (a b : Digit) : Digit :=
  if a = 1 then (if b = 1 then t.1 else t.2.1)
  else (if b = 1 then t.2.2 else 0)

def tilted (p q r : I → Digit) (t : Payoffs) (i : I) : Digit :=
  threeOffsets t (p i * q i) (p i * r i) * p i

lemma tilted_sub (p q r : I → Digit) (s t : Payoffs) :
    tilted p q r (s-t) = tilted p q r s - tilted p q r t := by
  funext i
  simp only [tilted,threeOffsets,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub]
  split <;> split <;> simp [sub_mul]

lemma offsets_distinct {t : Payoffs} (ht : t ≠ 0) : Differs (threeOffsets t) := by
  intro h
  have ne : -(1:Digit) ≠ 1 := by decide
  simp only [threeOffsets,ne,↓reduceIte] at h
  exact ht (Prod.ext h.2.2 (Prod.ext (h.1.symm.trans h.2.2) (h.2.1.symm.trans h.2.2)))

variable [Fintype I] {A : R → I → Digit}

def bills (A : R → I → Digit) (p q r : I → Digit) (t : Payoffs) : R → Digit :=
  resultVec A (tilted p q r t)

/-- A collision between two of the 27 responses gives a coherent,
    nonconstant offset. Only three ternary coefficients are used. -/
theorem collision_solves (hp : Quiet A p) (hq : Quiet A q) (hr : Quiet A r)
    (h : SignedFrame p q r) {s t : Payoffs} (ne : s ≠ t)
    (eq : bills A p q r s = bills A p q r t) : ∃ v, Quiet A v ∧ Live v := by
  have hw : Quiet A (tilted p q r (s-t)) := by
    intro j
    rw [tilted_sub,dot_sub_right]
    exact sub_eq_zero.mpr (congrFun eq j)
  exact fourth_exit hp hq hr hw h (fun _ => rfl) (offsets_distinct (sub_ne_zero.mpr ne))

theorem distinct_bills (hp : Quiet A p) (hq : Quiet A q) (hr : Quiet A r)
    (h : SignedFrame p q r) (no : ¬ ∃ v, Quiet A v ∧ Live v) :
    Injective (bills A p q r) := by
  intro s t e
  by_contra ne
  exact no (collision_solves hp hq hr h ne e)

theorem two_rows [Fintype R] (hp : Quiet A p) (hq : Quiet A q) (hr : Quiet A r)
    (h : SignedFrame p q r) (small : Fintype.card R ≤ 2) : ∃ v, Quiet A v ∧ Live v := by
  by_contra bad
  have few := Fintype.card_le_of_injective _ (distinct_bills hp hq hr h bad)
  simp only [Payoffs,Fintype.card_prod,Fintype.card_fun,Digit,Fintype.card_fin] at few
  have bound : 3 ^ Fintype.card R ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide) small
  omega

end Xinghan.Plane
