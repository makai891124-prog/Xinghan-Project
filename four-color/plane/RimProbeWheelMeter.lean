import RimProbeWheelSum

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

def acrossMark (B : ℕ → V → Hue) (a b : V) (n : ℕ) : Prop :=
  (B n a = q2 ∧ B (n+10) b = q2) ∨ (B n b = q2 ∧ B (n+10) a = q2)

def acrossCount (B : ℕ → V → Hue) (a b : V) : ℕ :=
  ∑ t : Time, if acrossMark B a b t.val then 1 else 0

lemma acrossCount.symm (B : ℕ → V → Hue) (a b : V) :
    acrossCount B a b = acrossCount B b a := by
  unfold acrossCount
  apply Finset.sum_congr rfl
  intro i _
  rw [show acrossMark B a b i.val ↔ acrossMark B b a i.val from or_comm]

lemma acrossMark.back (g : recursTwenty x B) (d : a ≠ x) (e : b ≠ x)
    (h : acrossMark B a b (n+10)) : acrossMark B a b n := by
  unfold acrossMark at h
  rw [show n+10+10=n+20 by omega,g _ _ d,g _ _ e] at h
  exact h.elim (fun w => .inr w.symm) (fun w => .inl w.symm)

lemma acrossMark.tick (g : recursTwenty x B) (d : a ≠ x) (e : b ≠ x)
    (h : acrossMark B a b n) : acrossMark B a b (loopTick n).val := by
  change acrossMark B a b (n%10)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases k : n < 10
    · rwa [Nat.mod_eq_of_lt k]
    rw [show n%10=(n-10)%10 by omega]
    apply ih _ (by omega)
    apply acrossMark.back g d e
    rwa [Nat.sub_add_cancel (by omega)]

lemma wheel_count_le {I J : Type} [Fintype I] [DecidableEq J] {f : I → ℕ}
    {Y : Finset J} {g : J → ℕ} (h : I → J) (u : Injective h)
    (e : ∀ i, h i ∈ Y) (k : ∀ i, f i ≤ g (h i)) :
    (∑ i, f i) ≤ ∑ j ∈ Y, g j := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => k i)).trans ?_
  rw [←Finset.sum_image u.injOn]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  exact Finset.image_subset_iff.mpr fun i _ => e i
end Frontier

end Xinghan.Plane
