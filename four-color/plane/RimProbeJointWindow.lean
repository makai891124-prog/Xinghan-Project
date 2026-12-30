import RimProbeJointBit

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {F G : V → Bool} {L : V → ℤ} {A : Fin 5 → V → Bool}
open Xinghan.Ten Kempe
variable {y : Fin 5 → V} {β : Fin 5 → Bool} {B : ℕ → V → Hue}

variable [Fintype V]

lemma dialRun.firstSigns (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    fiveSigns (firstWindow B n) (ringShift p (tickAt (loopTick n))) := by
  intro i j
  have t (r : Fin 5) :
      B (n+i.val) (ringShift p (tickAt (loopTick n)) r) = lockB (r-2*i) := by
    have v := vertex_at (b (n+i.val)).1 (tickAt (loopTick n) + r)
    rwa [tick_short,add_sub_add_left_eq_sub] at v
  unfold changesAt firstWindow
  rw [t,t,first_on_rim]

lemma dialRun.firstPairs (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    consecutiveBits (firstWindow B n) R x := by
  intro a v e
  have t (m) := two_pulses _ _ _ _ ((b m).2 a e.1) ((b m).2 v e.2.1)
    (rim_rows.mp (orbit_mem.mp (b m).1).1 e) (rim_rows.mp (orbit_mem.mp (b (m+1)).1).1 e)
  exact ⟨t n,t (n+1),t (n+2),t (n+3)⟩

def sameBit (B : ℕ → V → Hue) (n : ℕ) (a b : V) :=
  (B n a).1 = (B n b).1

theorem FullFan.edge_three_times (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    ∃ u v, omitAt R x u v ∧ sameBit B n u v ∧ ¬sameBit B (n+1) u v ∧
      sameBit B (n+2) u v ∧ ¬sameBit B (n+3) u v ∧ sameBit B (n+4) u v := by
  obtain ⟨u,v,w,t⟩ := (h.rotate_five _).five_alternate z (b.firstSigns n) (b.firstPairs n)
  have l := b.firstPairs n u v w
  have r : ∀ i j : Bool, (i ^^ j) = false → i = j := by decide
  have s : ∀ i j : Bool, (i ^^ j) = true → i ≠ j := by decide
  exact ⟨u,v,w,r _ _ t.1,s _ _ (l.1.resolve_left (by simp [t.1])),r _ _ t.2.1,
    s _ _ (l.2.2.1.resolve_left (by simp [t.2.1])),r _ _ t.2.2⟩
end Frontier

end Xinghan.Plane
