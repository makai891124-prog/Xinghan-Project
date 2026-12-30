import RimProbePortStep

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy Kempe Xinghan.Cuts
variable {w r u : Fin 5 → Hue} {a b c d e : Hue} {i j s : Fin 5}
variable {V : Type} {R : V → V → Prop} {x : V} {p : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue}

open Xinghan.Ten
variable {t : Time} {B : ℕ → V → Hue} {y : Fin 5 → V} {β : Fin 5 → Bool}

def portTick (t : Time) : Fin 5 := 3 * tickAt t

lemma portTick.advance (t : Time) : portTick (t+1) = portTick t + 1 := by
  rw [portTick,portTick,tick_step,mul_add]
  rfl

lemma portTick.start (t : Time) : 2 * portTick t = tickAt t :=
  (by decide : ∀ j : Fin 5, 2*(3*j)=j) _

lemma portTick.read : f ∘ p = portFace (portTick t) ↔
    f ∘ ringShift p (tickAt t) = lockB := by
  constructor
  · intro h
    rw [← portTick.start]
    exact (congrArg (fun w => ringShift w (2*portTick t)) h).trans
      (portFace.access (portTick t))
  intro h
  funext i
  simpa only [comp_apply,portFace,ringShift,portTick.start,
    show tickAt t + (i-tickAt t) = i by simp] using congrFun h (i-tickAt t)

theorem portTick.sealed (t : Time) :
    (∃! r, ringFills (portOuter (portTick t)) r) ∧
      ∀ i, (portFace (portTick t) i = q2 ↔ portFace (portTick (t+1)) i = q1) ∧
        (portFace (portTick t) i = q3 ↔ portFace (portTick (t+1)) i = q2) := by
  rw [portTick.advance]
  exact ⟨⟨_,portInner.fills _,fun _ h => portInner.unique h⟩,portFace.pulse_step _⟩

theorem DiskSum.no_star_lift (d : DiskSum R x p) {C : Time → V → Hue}
    (a : ∀ t, Proper (omitAt R x) (C t))
    (b : ∀ t, C t ∘ p = portFace (portTick t))
    (c : ∀ t, pulse (C t) (C (t+1)) x) : False :=
  d.no_ten_loop a (fun t => portTick.read.mp (b t)) c
end Frontier

end Xinghan.Plane
