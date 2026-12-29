import Switches

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D I : Type} {G : Hypermap D} {b : D → Bool} {u : D → Digit}


/-- Read out one column at a time. Such a masked vector is *not* required
    to be a legal flux. Only the recombined live vector will be used. -/
def single (u : D → Digit) (j : D → I) (i : I) (x : D) : Digit :=
  if j x = i then u x else 0

def matrix (G : Hypermap D) (u : D → Digit) (j : D → I) (x : D) (i : I) : Digit :=
  balanceAt G (single u j i) x

variable [Fintype I]

lemma sum_scale (G : Hypermap D) (u : D → Digit) (j : D → I) (s : I → Digit)
    (x : D) (n : ℕ) :
    total G.face (fun y => scale u j s (G.node (G.node y))) x n =
      ∑ i, total G.face (fun y => single u j i (G.node (G.node y))) x n * s i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total,add_mul,Finset.sum_add_distrib,ih]
    congr 1
    rw [Finset.sum_eq_single (j (G.node (G.node (G.face^[n+1] x))))]
    · simp [single,scale]
    · intro i _ hi
      rw [single,ite_eq_right (Ne.symm hi),zero_mul]
    · simp

theorem read_matrix (G : Hypermap D) (u : D → Digit) (j : D → I) (s : I → Digit)
    (x : D) : balanceAt G (scale u j s) x = dot (matrix G u j x) s :=
  sum_scale G u j s x _

theorem arrow_prescribe (hu : Flux G b u) {j : D → I} (hj : Grouped G u j)
    {r : List D} (cert : Certificate (matrix G u j) r) (c : D → Digit) :
    ∃ v, Flux G b v ∧ ∀ x ∈ r, balanceAt G v x = c x := by
  obtain ⟨t,ht,hc⟩ := realize _ c cert
  refine ⟨_,vary_flux hu hj ht,?_⟩
  intro x hx
  rw [read_matrix]
  exact hc x hx

variable [Fintype D]

lemma face_entry (G : Hypermap D) (v : D → Digit) {x y : D} (h : G.cface x y) :
    balanceAt G v y = balanceAt G v x := charge_eq G.faceI _ h

/-- A list of representative positions. Several occurrences are allowed. -/
def ListsPins (G : Hypermap D) (b : D → Bool) (r : List D) : Prop :=
  ∀ x, b x = true ↔ ∃ y ∈ r, G.cface y x

theorem balance_list {r : List D} (hr : ListsPins G b r) (v : D → Digit) :
    Balanced G b v ↔ ∀ x ∈ r, balanceAt G v x = 0 := by
  constructor
  · exact fun h x hx => h x ((hr x).mpr ⟨x,hx,connect_refl _⟩)
  · intro h x hx
    obtain ⟨y,hy,he⟩ := (hr x).mp hx
    rw [face_entry G v he]
    exact h y hy

/-- Omit one marked face. The branching formula supplies its equation. -/
theorem leave_one (hp : G.Planar) (hc : G.Connected) (h : G.PlainCubic)
    (hb : Pins G b) (hu : Flux G b u) (root : D) {r : List D}
    (all : ∀ x, b x = true → G.cface root x ∨ ∃ y ∈ r, G.cface y x)
    (hz : ∀ x ∈ r, balanceAt G u x = 0) : Balanced G b u := by
  let z := reading G b u
  have only (x : D) (hx : charge G.face z x ≠ 0) : G.cface root x := by
    change charge G.face (reading G b u) x ≠ 0 at hx
    rw [pin_charge hb hu h.plain] at hx
    split at hx
    next he =>
      rcases all x he with cov|⟨y,hy,hyx⟩
      · exact cov
      · exact (hx ((face_entry G _ hyx).trans (hz _ hy))).elim
    next => exact (hx rfl).elim
  by_cases bad : ∃ x, charge G.face z x ≠ 0
  · have he := branch_formula hp hc h.cubic (hu.arrows hb h.cubic) bad
    let X := {q // defect G.face z q}
    let f : X → Unit := fun _ => ()
    have eq (v : X) : v.val = block (frel G.face) root := by
      obtain ⟨x,hx⟩ := block_surj (frel G.face) v.val
      rw [← hx]
      exact ((block_eq (fconnect_sym G.faceI) _ _).mpr
        (only x ((defect_at G.faceI z x).mp (hx.symm ▸ v.property)))).symm
    have inj : Injective f := fun a b _ => Subtype.ext ((eq a).trans (eq b).symm)
    have small : defects G.face z ≤ 1 := by
      exact le_trans (Fintype.card_le_of_injective f inj) (le_of_eq Fintype.card_unit)
    change defects G.face z = _ at he
    omega
  · apply (pins_signs hb hu h).mp
    exact ⟨hu.live hb h.cubic,hu.turns hb h.cubic,
      fun x => not_not.mp (fun e => bad ⟨x,e⟩)⟩

theorem certified_colour (hp : G.Planar) (hc : G.Connected) (h : G.PlainCubic)
    (hb : Pins G b) (hu : Flux G b u) (root : D) {r : List D}
    (all : ∀ x, b x = true → G.cface root x ∨ ∃ y ∈ r, G.cface y x)
    {j : D → I} (hj : Grouped G u j)
    (cert : Certificate (matrix G u j) r) : G.FourColorable := by
  obtain ⟨v,hv,he⟩ := arrow_prescribe hu hj cert (fun _ => 0)
  exact colour_pins hp h hb hv (leave_one hp hc h hb hv root all he)

end Xinghan.Plane
