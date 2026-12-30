import RimProbeExactTally

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable {F H : ℕ → V → Hue} {u v w : ℕ × V} {t m : ℕ}
variable {D : ℕ × V → Prop}

def tonePair (d e : Hue) : Prop := (d = q2 ↔ e = q1) ∧ (d = q3 ↔ e = q2)

structure Film (R : V → V → Prop) (x : V) (S : Finset V) (p : Fin 5 → V)
    (F : ℕ → V → Hue) : Prop where
  cover : CoversNames R S
  rim : ∀ i, p i ∈ S.erase x
  proper : ∀ t, t ≤ 10 → ∀ a b, omitAt R x a b → F t a ≠ F t b
  time : ∀ t, t < 10 → ∀ a, a ≠ x → tonePair (F t a) (F (t+1) a)
  lock : ∀ t, t ≤ 10 → ∀ i, F t (ringShift p (tickAt (loopTick t)) i) = lockB i

def activeSlot (x : V) (S : Finset V) (F H : ℕ → V → Hue) (u : ℕ × V) :=
  u.1 ≤ 10 ∧ u.2 ∈ S.erase x ∧ F u.1 u.2 ≠ H u.1 u.2

def arrowRule (R : V → V → Prop) (F H : ℕ → V → Hue) (u v : ℕ × V) : Prop :=
  (u.1 = v.1 ∧ (R u.2 v.2 ∨ R v.2 u.2) ∧ H u.1 u.2 = F v.1 v.2) ∨
  (u.2 = v.2 ∧ ((u.1+1 = v.1 ∧ ¬tonePair (H u.1 u.2) (F v.1 v.2)) ∨
    (v.1+1 = u.1 ∧ ¬tonePair (F v.1 v.2) (H u.1 u.2))))

def slotMove (R : V → V → Prop) (x : V) (S : Finset V)
    (F H : ℕ → V → Hue) (u v : ℕ × V) :=
  activeSlot x S F H u ∧ activeSlot x S F H v ∧ arrowRule R F H u v

def arrowClose (R : V → V → Prop) (x : V) (S : Finset V)
    (F H : ℕ → V → Hue) (D : ℕ × V → Prop) :=
  ∀ u v, slotMove R x S F H u v → D u → D v

def spliceAt (S : Finset V) (F H : ℕ → V → Hue) (D : ℕ × V → Prop) (t : ℕ) (a : V) :=
  if a ∈ S then if D (t,a) then H t a else F t a else q0

lemma arrowClose.safe (r : arrowClose R x S F H D)
    (l : activeSlot x S F H u) (k : activeSlot x S F H v)
    (a : D u) (b : ¬D v) : ¬ arrowRule R F H u v :=
  fun m => b (r _ _ ⟨l,k,m⟩ a)

lemma arrowRule.band (r : arrowRule R F H u v) : u.1 ≤ v.1 + 1 ∧ v.1 ≤ u.1 + 1 := by
  rcases r with ⟨e,_⟩|⟨_,⟨e,_⟩|⟨e,_⟩⟩ <;> omega
end Frontier

end Xinghan.Plane
