import RimProbeSeatRotor

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

variable {B : ℕ → V → Hue} {n : ℕ} {q y : Fin 5 → V} {β : Fin 5 → Bool}

def marksFrom (B : ℕ → V → Hue) (n : ℕ) (v : V) (i : Fin 5) :=
  B (n+2*i.val) v = q2

def fromTick (B : ℕ → V → Hue) (n m : ℕ) := B (n+m)

lemma doubled_hour (n : ℕ) (i : Fin 5) :
    tickAt (loopTick (n+2*i.val)) = tickAt (loopTick n) - i := by
  let u : Time := ⟨2*i.val,by omega⟩
  have d : tickAt u = -i := by
    change tickAt (⟨2*i.val, _⟩ : Time) = -i
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  rw [sub_eq_add_neg]
  exact (tick_translate n u).trans (congrArg (tickAt (loopTick n) + ·) d)

lemma folded_hour (b : ∀ j, rests x B (n+2*j)) (v : a ≠ x) (j : ℕ) :
    marksFrom B n a (halfHour j) ↔ fromTick B n (2*j) a = q2 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases m : j < 5
    · simp only [marksFrom,halfHour,Nat.mod_eq_of_lt m,fromTick]
    have d := ih (j-5) (by omega)
    have e : halfHour j = halfHour (j-5) := by apply Fin.ext; simp only [halfHour];omega
    rw [e,d,fromTick,fromTick,show n+2*j=n+2*(j-5)+10 by omega]
    exact b (j-5) a v

variable [Fintype V]

theorem dialRun.even_tape (b : dialRun (holes R x) p y x β B)
    (e : ∀ i, p i ≠ x) (l : tickAt (loopTick n) = 0)
    (u : ∀ j, rests x B (n+2*j)) :
    EvenTape R x p (marksFrom B n) (fromTick B n) where
  proper := fun _ _ _ t => rim_rows.mp (orbit_mem.mp (b _).1).1 t
  follows := fun r => (b (n+r)).2
  reads := fun i _ t => folded_hour u t i
  rim := by
    intro i j
    unfold marksFrom
    rw [vertex_at (b _).1,doubled_hour,l]
    exact (by decide : ∀ i j : Fin 5, lockB (i-(0-j)) = q2 ↔ j = 2-i) i j
  present := e
end Frontier

end Xinghan.Plane
