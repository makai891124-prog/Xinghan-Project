import RimProbeSwing

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

variable {B : ℕ → V → Hue} {n : ℕ} {q y : Fin 5 → V} {β : Fin 5 → Bool}

def triTrade (B : ℕ → V → Hue) (n : ℕ) (a b c : V) :=
  (overTen B n a q3 q1 ∧ overTen B n b q1 q0 ∧ overTen B n c q0 q3) ∨
  (overTen B n a q1 q3 ∧ overTen B n b q0 q1 ∧ overTen B n c q3 q0)

lemma EvenTape.join_three (h : EvenTape R x p M B)
    (u : omitAt R x a b ∨ omitAt R x b a)
    (v : omitAt R x a c ∨ omitAt R x c a)
    (l : trades B n a q1 q3) (r : trades B n b q1 q0) (s : trades B n c q3 q0) :
    triTrade B n a b c := by
  have m := (h.apart u (2*n+4)).1
  have o := (h.apart u (2*n+4+10)).1
  have p := (h.apart v (2*n+4)).1
  have t := (h.apart v (2*n+4+10)).1
  unfold trades at l r s
  unfold triTrade
  unfold overTen at l r s ⊢
  grind

theorem EvenTape.three_sites (h : EvenTape R x p M B) (f : fullFork M R x a) :
    ∃ y : Fin 5 → V, Injective y ∧
      (∀ i, (omitAt R x a (y i) ∨ omitAt R x (y i) a) ∧ forkAt M (y i) (i+4)) ∧
      ∀ n, triTrade B n a (y (halfHour n)) (y (halfHour (n+1))) := by
  obtain ⟨y,j,m⟩ := h.five_neighbours f
  refine ⟨y,j,fun i => ⟨(m i).1,(m i).2.1⟩,fun n => ?_⟩
  have v : halfHour (n+1) ≠ halfHour n := by
    rw [halfHour.succ]
    exact (by decide : ∀ i : Fin 5, i+1 ≠ i) _
  have r := (m (halfHour n)).1
  have s := (m (halfHour (n+1))).1
  apply h.join_three r s
  · exact (h.trade _ f.1).1.mp ⟨(h.rotor f).odd_ten _,(h.rotor f).odd_ten _⟩
  · exact (h.trade _ (h.apart r 0).2).2.1.mp ⟨((m _).2.2 _).mpr rfl,mt ((m _).2.2 _).mp v⟩
  exact (h.trade _ (h.apart s 0).2).2.2.1.mp ⟨mt ((m _).2.2 _).mp v.symm,((m _).2.2 _).mpr rfl⟩
end Frontier

end Xinghan.Plane
