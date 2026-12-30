import RimProbeSeatEdges

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

variable {B : ℕ → V → Hue} {n : ℕ} {q y : Fin 5 → V} {β : Fin 5 → Bool}

lemma forkAt.only_slot (v : forkAt M b (i+4)) (j : Fin 5) :
    ¬meetsSlot M b (j+1) ↔ j = i := by
  rw [meetsSlot,v,v]
  exact (by decide : ∀ i j : Fin 5, ¬((j+1 = i+4-1 ∨ j+1 = i+4+1) ∨
    (j+1+1 = i+4-1 ∨ j+1+1 = i+4+1)) ↔ j = i) i j

theorem EvenTape.five_neighbours (h : EvenTape R x p M B) (f : fullFork M R x a) :
    ∃ y : Fin 5 → V, Injective y ∧ ∀ i, (omitAt R x a (y i) ∨ omitAt R x (y i) a) ∧
      forkAt M (y i) (i+4) ∧ ∀ n, (hitsAgain B n (y i) ↔ halfHour n = i) := by
  choose z e using f.2.2
  let y (i : Fin 5) := z (i+4)
  have r (i n) : hitsAgain B n (y i) ↔ halfHour n = i := by
    rw [h.next_to f (e (i+4)).1,halfHour.succ]
    exact (e (i+4)).2.only_slot _
  refine ⟨y,?_,fun i => ⟨(e _).1,(e _).2,r i⟩⟩
  intro i j v
  have m := r j i.val
  rw [← v,r,halfHour.of_val] at m
  exact m.mp rfl

theorem EvenTape.neighbours_move (h : EvenTape R x p M B)
    (f : fullFork M R x a) (e : omitAt R x a b ∨ omitAt R x b a) :
    ∃ n, hitsAgain B n b := by
  by_contra! m
  have v (i : Fin 5) : meetsSlot M b i := by
    have k := h.next_to f e (i-1).val
    rw [halfHour.succ,halfHour.of_val,sub_add_cancel] at k
    exact by_contra fun t => m _ (k.mpr t)
  have y := (h.apart e 0).2
  obtain ⟨i,u|u⟩ := (h.spaced y).centre (v 0).lit
  · exact (u.miss ((by decide : ∀ i : Fin 5, i+1 ≠ i) i)
      ((by decide : ∀ i : Fin 5, i+1+1 ≠ i) i)) (v (i+1))
  exact u.miss (v _)

lemma hitsAgain.ne (d : hitsAgain B n a) : B (2*n+3) a ≠ B (2*n+3+10) a := by
  unfold hitsAgain at d
  intro e
  rw [e] at d
  by_cases u : B (2*n+3+10) a = q2
  · exact d.mp u u
  exact u (d.mpr u)

end Frontier

end Xinghan.Plane
