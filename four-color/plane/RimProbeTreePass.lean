import RimProbeTreeCost

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}
variable {N m j : ℕ} {i : Fin 5}

variable {E : V → V → Prop} {F : V → Prop} {A D : Finset V}
variable {P : V × V → Prop}

def passingArcs (R : V → V → Prop) (x : V) (S : Finset V)
    (B : ℕ → V → Hue) (n : ℕ) :=
  (netArcs (omitAt R x) S).filter (fun e => acrossMark B e.1 e.2 n)

lemma passingArcs.total (R : V → V → Prop) (x : V) (S : Finset V) (B : ℕ → V → Hue) :
    (∑ t : Time, (passingArcs R x S B t.val).card) = directedAcross R x S B := by
  unfold directedAcross acrossCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [passingArcs,netArcs,Finset.sum_boole]

lemma passingArcs.short (g : recursTwenty x B) (n : ℕ) :
    passingArcs R x S B n ⊆ passingArcs R x S B (loopTick n).val := by
  rintro ⟨a,b⟩ u
  obtain ⟨m,e⟩ := Finset.mem_filter.mp u
  have r := (netArcs.mem.mp m).2.2
  exact Finset.mem_filter.mpr ⟨m,acrossMark.tick g r.1 r.2.1 e⟩

lemma colour_exchange (c d : Hue) (y : (c = q1 ↔ d = q1)) (r : (c = q3 ↔ d = q3))
    (t : c ≠ d) : (c = q0 ∧ d = q2) ∨ (c = q2 ∧ d = q0) := by
  have s : ∀ b : Hue, b = q0 ∨ b = q1 ∨ b = q2 ∨ b = q3 := by decide
  rcases s c with e|e|e|e <;> rcases s d with i|i|i|i <;>
    subst c <;> subst d <;> revert y r t <;> decide

lemma passingArcs.contains (m : fixedHue x (B n) (B (n+10)) q1)
    (r : fixedHue x (B n) (B (n+10)) q3)
    (p : ∀ a b, omitAt R x a b → B n a ≠ B n b) :
    netArcs (omitAt R x) (recolouredSet S x (B n) (B (n+10))) ⊆
    passingArcs R x S B n := by
  rintro ⟨a,b⟩ u
  obtain ⟨i,j,e⟩ := netArcs.mem.mp u
  obtain ⟨l,d,w⟩ := recolouredSet.mem.mp i
  obtain ⟨k,t,h⟩ := recolouredSet.mem.mp j
  refine Finset.mem_filter.mpr ⟨netArcs.mem.mpr ⟨d,t,e⟩,?_⟩
  rcases colour_exchange _ _ (m a l) (r a l) w with y|y <;>
    rcases colour_exchange _ _ (m b k) (r b k) h with b|b
  · exact (p _ _ e (y.1.trans b.1.symm)).elim
  · exact .inr ⟨b.1,y.2⟩
  · exact .inl ⟨y.1,b.2⟩
  exact (p _ _ e (y.1.trans b.1.symm)).elim
end Frontier

end Xinghan.Plane
