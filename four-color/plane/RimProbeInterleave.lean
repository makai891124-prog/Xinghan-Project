import RimProbeMiddleEdges

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}
variable {w₀ : Fin 10 → V}
variable {p : Fin 5 → V}
variable {q r : Fin 5 → V} {s t l₀ : Fin 5}

def mergeTen (q r : Fin 5 → V) (i : Fin 10) :=
  let j : Fin 5 := ⟨i.val/2,by omega⟩
  if i.val % 2 = 0 then q j else r j

lemma merge_even (q r : Fin 5 → V) (i : Fin 5) : mergeTen q r (evenIdx i) = q i := by
  revert i
  apply five_ind (P:=fun i => mergeTen q r (evenIdx i) = q i) <;> rfl

lemma merge_odd (q r : Fin 5 → V) (i : Fin 5) : mergeTen q r (oddIdx i) = r i := by
  revert i
  apply five_ind (P:=fun i => mergeTen q r (oddIdx i) = r i) <;> rfl

lemma merge_position (i : Fin 10) : ∃ j, i = evenIdx j ∨ i = oddIdx j :=
  (show ∀ i : Fin 10, ∃ j, i = evenIdx j ∨ i = oddIdx j by decide) i

lemma merge_injective (a : Injective q) (b : Injective r) (y : ∀ i j, r i ≠ q j) :
    Injective (mergeTen q r) := by
  intro i j e
  obtain ⟨s,w⟩ := merge_position i
  obtain ⟨t,v⟩ := merge_position j
  rcases w with rfl|rfl <;> rcases v with rfl|rfl <;>
    simp only [merge_even,merge_odd] at e
  · exact congrArg evenIdx (a e)
  · exact (y t s e.symm).elim
  · exact (y s t e).elim
  exact congrArg oddIdx (b e)

lemma merge_step (h : ∀ i, R (q i) (r i) ∧ R (r i) (q (i+1)))
    {i j : Fin 10} (d : i.val+1 = j.val) : R (mergeTen q r i) (mergeTen q r j) := by
  have close : ∀ i j : Fin 10, i.val+1 = j.val → ∃ s : Fin 5,
      (i = evenIdx s ∧ j = oddIdx s) ∨ (i = oddIdx s ∧ j = evenIdx (s+1)) := by decide
  obtain ⟨s,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := close i j d
  · rw [merge_even,merge_odd];exact (h s).1
  rw [merge_odd,merge_even];exact (h s).2

end Frontier

end Xinghan.Plane
