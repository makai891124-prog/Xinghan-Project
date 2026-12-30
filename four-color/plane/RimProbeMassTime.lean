import RimProbeMassPhase

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable [Fintype V]

theorem FullFan.phase_next (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    phaseBit R S x (B (n+1)) = !phaseBit R S x (B n) := by
  obtain ⟨v,u,_⟩ := orbit_mem.mp (b n).1
  exact (h.rotate_five _).phase_change z (funext u) (rim_rows.mp v) (b n).2

theorem FullFan.phase_five (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    phaseBit R S x (B (n+5)) = !phaseBit R S x (B n) := by
  rw [h.phase_next z b (n+4),h.phase_next z b (n+3),h.phase_next z b (n+2),
    h.phase_next z b (n+1),h.phase_next z b n,Bool.not_not,Bool.not_not]

theorem FullFan.phase_ten (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    phaseBit R S x (B (n+10)) = phaseBit R S x (B n) := by
  rw [h.phase_five z b (n+5),h.phase_five z b n,Bool.not_not]

theorem FullFan.no_hue_after_five (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) (d : Hue) :
    ¬fixedHue x (B n) (B (n+5)) d := by
  intro t
  have e : tickAt (loopTick (n+5)) = tickAt (loopTick n) := by
    have l := tick_translate n (5 : Time)
    exact l.trans (add_zero _)
  obtain ⟨v,u,_⟩ := orbit_mem.mp (b n).1
  obtain ⟨r,s,_⟩ := orbit_mem.mp (b (n+5)).1
  rw [e] at s
  have w := (h.rotate_five _).phase_same z (funext u) (rim_rows.mp v)
    (funext s) (rim_rows.mp r) t
  rw [h.phase_five z b n] at w
  cases l : phaseBit R S x (B n) <;> simp [l] at w

theorem FullFan.two_same_phase
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (a : f ∈ orbitRows (holes R x) p (afterJoint q) 0 β) :
    ∃ g ∈ orbitRows (holes R x) p (afterJoint q) 0 β,
      phaseBit R S x g = phaseBit R S x f ∧ ¬agreeTwo g f x := by
  obtain ⟨B,r,b⟩ := (h.joint_views z.toCriticalNet k).run_start a x
  subst f
  have u := (b 10).1
  rw [loop_ten 0] at u
  exact ⟨_,u,h.phase_ten z b 0,h.no_ten_offset z b 0⟩
end Frontier

end Xinghan.Plane
