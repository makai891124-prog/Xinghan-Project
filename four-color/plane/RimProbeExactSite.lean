import RimProbeExactTrace

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable [Fintype V]
variable {s i j : Fin 5} {r l₁ l₂ : Hue}

theorem FullFan.change_on_net (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    ∃ v ∈ S.erase x, ¬ ((B (n+10) v = q1 ↔ B n v = q1) ∧
      (B (n+10) v = q2 ↔ B n v = q2)) := by
  by_contra! e
  let A : Time → V → Hue := fun t v => if v ∈ S then B (n+t.val) v else q0
  apply (h.rotate_five (tickAt (loopTick n))).no_ten_loop z (A:=A)
  · intro t
    apply rim_rows.mpr
    intro i j w
    have a := z.names _ _ w.2.2
    simp only [A,ite_eq_left a.1,ite_eq_left a.2]
    exact rim_rows.mp (orbit_mem.mp (b (n+t.val)).1).1 w
  · intro t
    funext i
    have a := (orbit_mem.mp (b (n+t.val)).1).2.1 i
    rw [tick_translate,add_assoc] at a
    have l : ringShift (ringShift p (tickAt (loopTick n))) (tickAt t) i ∈ S :=
      (z.names _ _ (h.spoke (tickAt (loopTick n) + (tickAt t + i)))).2
    simp only [comp_apply,A,ite_eq_left l]
    exact a
  intro t v w
  by_cases r : v ∈ S
  · simp only [A,ite_eq_left r]
    by_cases j : t = 9
    · subst t
      have l := (b (n+9)).2 v w
      have m := e v (Finset.mem_erase.mpr ⟨w,r⟩)
      exact ⟨l.1.trans m.1,l.2.trans m.2⟩
    have m : (t+1).val = t.val+1 := (by decide : ∀ t : Time, t ≠ 9 →
      (t+1).val = t.val+1) _ j
    rw [m,← Nat.add_assoc n t.val 1]
    exact (b _).2 v w
  simp only [A,ite_eq_right r]
  decide

theorem FullFan.deep_change (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ) :
    ∃ v ∈ S.erase x, (∀ i, v ≠ p i ∧ v ≠ q i) ∧
      ∃ d, (d = q1 ∨ d = q2) ∧ ¬(B (n+10) v = d ↔ B n v = d) := by
  obtain ⟨v,t,e⟩ := h.change_on_net z b n
  have l : B n v ≠ B (n+10) v := fun r => e (by rw [r]; exact ⟨Iff.rfl,Iff.rfl⟩)
  refine ⟨v,t,fun i => ⟨fun r => l (r.symm ▸ (b.ten_rim i n).1),
    fun r => l (r.symm ▸ (b.ten_rim i n).2)⟩,?_⟩
  rcases not_and_or.mp e with u|u
  · exact ⟨_,.inl rfl,u⟩
  exact ⟨_,.inr rfl,u⟩
end Frontier

end Xinghan.Plane
