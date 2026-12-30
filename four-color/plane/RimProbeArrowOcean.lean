import RimProbeArrowTwist

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Relation Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b : V} {p q y : Fin 5 → V} {S : Finset V}
variable {F H B : ℕ → V → Hue} {n : ℕ} {β : Fin 5 → Bool}
variable {A : Time → V → Bool → Hue}
variable {u v w : SlotLit V} {i j : Time} {s d : Bool}

theorem DiskSum.twisted [Fintype V] (d : DiskSum R x p)
    (l : Film R x S p F) (r : Film R x S p H)
    (a : sameAway x (F 10) (H 0)) (b : sameAway x (H 10) (F 0)) :
    ∃ u, halfOrbit R x (joinFilms F H) u ∧ halfOrbit R x (joinFilms F H) (flipLit u) :=
  (l.twist r a b).both_ways (d.grid_bind (l.joined_lock r))

variable [Fintype V]

theorem FullFan.twisted_run (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ)
    (e : sameAway x (B (n+20)) (B n)) :
    let T := joinFilms (fromTick B n) (fromTick B (n+10))
    ∃ u, halfOrbit R x T u ∧ halfOrbit R x T (flipLit u) := by
  have l := h.film z b n
  have r := h.film z b (n+10)
  rw [loop_ten] at r
  have g := (h.rotate_five _).grid_bind z (l.joined_lock r)
  exact (l.twist r (fun _ _ => rfl) e).both_ways g

theorem FullFan.two_orientations
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ) :
    let T := joinFilms (fromTick B n) (fromTick B (n+10))
    ∃ u, halfOrbit R x T u ∧ halfOrbit R x T (flipLit u) :=
  h.twisted_run z b n (h.twenty z k d b n)
end Frontier

end Xinghan.Plane
