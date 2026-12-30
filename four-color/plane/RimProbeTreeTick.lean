import RimProbeTreeUpper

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


lemma acrossMark.forward (g : recursTwenty x B) (d : a ≠ x) (e : b ≠ x)
    (h : acrossMark B a b n) : acrossMark B a b (n+10) := by
  unfold acrossMark at *
  rw [show n+10+10=n+20 by omega,g n a d,g n b e]
  tauto

lemma passingArcs.normal (g : recursTwenty x B) (n : ℕ) :
    passingArcs R x S B (loopTick n).val = passingArcs R x S B n := by
  apply Finset.Subset.antisymm _ (passingArcs.short g n)
  change passingArcs R x S B (n%10) ⊆ _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases k : n < 10
    · rw [Nat.mod_eq_of_lt k]
    rw [show n%10=(n-10)%10 by omega]
    apply Finset.Subset.trans (ih (n-10) (by omega))
    rintro ⟨a,b⟩ u
    obtain ⟨m,e⟩ := Finset.mem_filter.mp u
    have r := (netArcs.mem.mp m).2.2
    have w := acrossMark.forward g r.1 r.2.1 e
    rw [Nat.sub_add_cancel (by omega)] at w
    exact Finset.mem_filter.mpr ⟨m,w⟩

lemma passingArcs.empty_of_rest (t : markRun R x B) (p : rests x B n) :
    passingArcs R x S B n = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨a,b⟩ w
  obtain ⟨m,v⟩ := Finset.mem_filter.mp w
  have r := (netArcs.mem.mp m).2.2
  apply t.apart n _ _ r
  rcases v with v|v
  · exact v.1.trans ((p b r.2.1).mpr v.2).symm
  exact ((p a r.1).mpr v.2).trans v.1.symm
end Frontier

end Xinghan.Plane
