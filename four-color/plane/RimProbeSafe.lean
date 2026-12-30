import RimProbeFour

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

variable {a b c d : Ink} {t u : List Ink}

variable {p q : Probe}

variable {F H : List Ink → Prop} {e z : Ink}

/-- There must be at least three positions for a replacement with
    distinct left and right positions. -/
def Legal : Probe → Prop
  | .pair | .tri => True
  | .rotate p | .ear p | .fold p => Legal p
  | .swap p => 3 ≤ p.size ∧ Legal p

lemma Probe.lower (p : Probe) : 2 ≤ p.size := by
  induction p <;> simp only [Probe.size] <;> omega

inductive Safe (F : List Ink → Prop) : ℕ → Prop
  | two (h : ready F 2) : Safe F 2
  | three (h : ready F 3) : Safe F 3
  | four (h : Four F) : Safe F 4
  | five (h : Five F) : Safe F 5

variable {n : ℕ}

lemma Safe.spin (k : Safe F n) : Safe (spun F) n := by
  cases k with
  | two h =>
    obtain ⟨t,h,j⟩ := h
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp j
    exact .two ⟨_,spin_word (t:=[b,a]) h,rfl⟩
  | three h => exact .three (small_turn h)
  | four h => exact .four h.spin
  | five h => exact .five h.spin

lemma Safe.change (k : Safe F n) (e : 3 ≤ n) : Safe (changed F) n := by
  cases k with
  | two => omega
  | three h => exact .three (small_change h)
  | four h => exact .four h.change
  | five h => exact .five h.change

lemma Safe.pop (k : Safe F (n+1)) (e : 2 ≤ n) : Safe (popped F) n := by
  generalize t : n+1 = m at k
  cases k with
  | two => omega
  | three h => rw [show n = 2 by omega];exact .two (small_pop h)
  | four h => rw [show n = 3 by omega];exact .three h.pop
  | five h => rw [show n = 4 by omega];exact .four h.pop

lemma Safe.join (k : Safe F (n+2)) (e : 2 ≤ n) : Safe (joined F) n := by
  generalize t : n+2 = m at k
  cases k with
  | two => omega
  | three => omega
  | four h => rw [show n = 2 by omega];exact .two h.join
  | five h => rw [show n = 3 by omega];exact .three h.join

theorem safe_pass (h : Legal p) (k : Safe F p.size) : Pass F p := by
  induction p generalizing F with
  | pair =>
    rw [Probe.size] at k
    cases k with
    | two w =>
      obtain ⟨t,g,e⟩ := w
      exact ⟨t,g.1,g.2,e⟩
  | tri =>
    rw [Probe.size] at k
    cases k with
    | three w =>
      obtain ⟨t,g,e⟩ := w
      exact ⟨t,g.1,g.2,e⟩
  | rotate p ih => exact root_spin (ih h k.spin)
  | ear p ih => exact root_pop (ih h (k.pop p.lower))
  | fold p ih => exact root_join (ih h (k.join p.lower))
  | swap p ih => exact root_change (ih h.2 (k.change h.1))

theorem five_pass (k : Five F) (h : Legal p) (e : p.size = 5) : Pass F p :=
  safe_pass h (e.symm ▸ Safe.five k)

end Frontier

end Xinghan.Plane
