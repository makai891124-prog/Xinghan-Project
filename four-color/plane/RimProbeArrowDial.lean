import RimProbeArrowPath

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

lemma tick_sum (n m : ℕ) :
    tickAt (loopTick (n+m)) = tickAt (loopTick n) + tickAt (loopTick m) := by
  have i : loopTick (n+m) = loopTick n + loopTick m := by
    apply Fin.ext
    simp only [loopTick,Fin.val_add]
    omega
  rw [i]
  exact (by decide : ∀ s t : Time, tickAt (s+t) = tickAt s + tickAt t) _ _

variable [Fintype V]

theorem FullFan.film (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    Film R x S (ringShift p (tickAt (loopTick n))) (fromTick B n) := by
  refine ⟨z.names,?_,?_,?_,?_⟩
  · intro i
    have t := h.spoke (tickAt (loopTick n)+i)
    exact Finset.mem_erase.mpr ⟨(z.simple.diff _ _ t).symm,(z.names _ _ t).2⟩
  · exact fun t _ _ _ i => rim_rows.mp (orbit_mem.mp (b (n+t)).1).1 i
  · exact fun t _ => (b (n+t)).2
  intro t _ i
  have a := (orbit_mem.mp (b (n+t)).1).2.1 i
  rw [tick_sum,add_assoc] at a
  exact a

theorem FullFan.forced_path (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    ∃ a b, activeSlot x S (fromTick B n) (fromTick B (n+10)) (0,a) ∧
      Relation.ReflTransGen (slotMove R x S (fromTick B n) (fromTick B (n+10))) (0,a) (10,b) := by
  have l := h.film z b n
  have r := h.film z b (n+10)
  rw [loop_ten] at r
  exact ((h.rotate_five _).open_films z).path l r (fun _ _ => rfl)

theorem dialRun.active_interior
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (m : activeSlot x S (fromTick B n) (fromTick B (n+10)) v) :
    ∀ i, v.2 ≠ p i ∧ v.2 ≠ q i := by
  have r := m.2.2
  unfold fromTick at r
  rw [show n+10+v.1 = n+v.1+10 by omega] at r
  intro i
  obtain ⟨a,c⟩ := b.ten_rim i (n+v.1)
  exact ⟨fun k => r (by rw [k,a]),fun k => r (by rw [k,c])⟩
end Frontier

end Xinghan.Plane
