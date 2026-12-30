import RimProbeSwingStar

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

variable {B : ℕ → V → Hue} {n : ℕ} {q y : Fin 5 → V} {β : Fin 5 → Bool}

open Xinghan.Ten
variable [Fintype V]

theorem FullFan.rest_tape
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (u : rests x B n) :
    EvenTape R x (ringShift p (tickAt (loopTick n))) (marksFrom B n) (fromTick B n) := by
  have l := b.decade (no_apex_on_rim z.simple h.toApexRim) u
  have r (j : ℕ) : rests x B (n+2*j) := by
    induction j with
    | zero => exact u
    | succ j ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,h.rests_alternate z k d b c (n+2*j+1),
        h.rests_alternate z k d b c (n+2*j),not_not]
      exact ih
  exact ⟨fun _ _ _ t => rim_rows.mp (orbit_mem.mp (b _).1).1 t,
    fun r => (b (n+r)).2,fun i _ t => folded_hour r t i,l.rim,l.present⟩

theorem FullFan.rest_moves_zero
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (u : rests x B n) :
    ¬fixedHue x (B n) (B (n+10)) q0 := by
  have t := h.rest_tape z k c d b u
  obtain ⟨a,f,_⟩ := (h.rotate_five _).rotor z t
  obtain ⟨y,_,w,m⟩ := t.three_sites f
  let v := y (halfHour 8)
  have g : v ≠ x := (t.apart (w (halfHour 8)).1 0).2
  intro r
  have l := r v g
  have s := h.twenty z k d b n v g
  have e := h.twenty z k d b (n+10) v g
  have i : trades (fromTick B n) 8 v q1 q0 :=
    (m 8).imp (fun a => a.2.1) (fun a => a.2.1)
  change (B (n+20) v = q1 ∧ B (n+30) v = q0) ∨
    (B (n+20) v = q0 ∧ B (n+30) v = q1) at i
  rw [← show n+10+20 = n+30 by omega,e,s] at i
  have : q1 ≠ q0 := by decide
  grind

theorem FullFan.rest_moves_three
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (u : rests x B n) (t : Hue) (i : t ≠ q2) :
    ¬fixedHue x (B n) (B (n+10)) t := by
  obtain ⟨a,v,r,l,_,m⟩ := h.one_return z b u
  have w := m.different r.1 l.2.1
  change ¬fixedHue x (B n) (B (n+10)) q1 ∧ ¬fixedHue x (B n) (B (n+10)) q3 at w
  rcases (by decide : ∀ t : Hue, t ≠ q2 → t = q0 ∨ t = q1 ∨ t = q3) t i with rfl|rfl|rfl
  · exact h.rest_moves_zero z k c d b u
  · exact w.1
  exact w.2
end Frontier

end Xinghan.Plane
