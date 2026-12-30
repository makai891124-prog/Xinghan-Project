import RimProbeQuartetBlock

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}

open Relation
variable {F H : ℕ → V → Hue} {i j : ℕ} {u : ℕ × V}

/-- A triangle with one site attempting to cross all ten time cuts. -/
theorem Film.quartet (l : Film R x S p F) (r : Film R x S p H)
    (join : ∀ a ∈ S.erase x, F 10 a = H 0 a)
    (u : omitAt R x a b) (v : omitAt R x a c) (w : omitAt R x b c)
    (cut : ∀ i, i < 10 → ¬tonePair (H i a) (F (i+1) a))
    (avoid : ∀ i, i < 10 → H i a ≠ F i b ∧ H i a ≠ F i c)
    (y : F 0 b = H 0 b) (z : F 0 c = H 0 c) : False := by
  let Q (i : ℕ) := if i = 10 then F 0 a else H i a
  have d (i : ℕ) (h : i < 10) : verticalStep (F i a) (H i a) :=
    (verticalStep.criterion (l.time i h a u.1)).mpr (cut i h)
  have t (i : ℕ) (h : i < 10) : FourNames (F i a) (F i b) (F i c) (H i a) :=
    ⟨l.proper i (by omega) a b u,l.proper i (by omega) a c v,(d i h).apart,
      l.proper i (by omega) b c w,(avoid i h).1.symm,(avoid i h).2.symm⟩
  have m := join a (Finset.mem_erase.mpr ⟨u.1,(r.cover _ _ u.2.2).1⟩)
  have o := (join b (Finset.mem_erase.mpr ⟨w.1,(r.cover _ _ w.2.2).1⟩)).trans y.symm
  have e := (join c (Finset.mem_erase.mpr ⟨w.2.1,(r.cover _ _ w.2.2).2⟩)).trans z.symm
  apply Quartet.impossible (P:=fun i => F i a) (Q:=Q) (L:=fun i => F i b) (M:=fun i => F i c)
  refine ⟨?_,fun i h => l.time i h a u.1,fun i h => l.time i h b w.1,
    fun i h => l.time i h c w.2.1,m,rfl,o,?_⟩
  · intro i h
    rcases eq_or_lt_of_le h with rfl|k
    · rw [m,o,e]
      exact fourth_swap (t 0 (by decide))
    simpa only [Q,ite_eq_right (ne_of_lt k)] using t i k
  intro i h
  simpa only [Q,ite_eq_right (ne_of_lt h)] using d i h
end Frontier

end Xinghan.Plane
