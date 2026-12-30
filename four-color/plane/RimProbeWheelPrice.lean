import RimProbeWheelThree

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

theorem quarterBeat.price
    (q : quarterBeat B a N) (r : markRun R x B)
    (u : omitAt R x a b) (v : omitAt R x a c) (w : omitAt R x b c) (g : recursTwenty x B) :
    5 ≤ 3 * (pitchCost B N b + pitchCost B N c) + echoCost B N b c := by
  have s := Finset.sum_le_sum (s:=Finset.univ) (fun (j : Fin 5) _ => q.charge r u v w j.val)
  simp only [arcPair,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at s
  have f (i : V) (e : i ≠ x) (m : ℕ) (k : m < 5) :
      (∑ j : Fin 5, arcPitch B i N (j.val+m)) = pitchCost B N i := g.pitch e ⟨m,k⟩
  rw [f _ u.2.1 1 (by decide),f _ v.2.1 1 (by decide),
      f _ u.2.1 2 (by decide),f _ v.2.1 2 (by decide)] at s
  simp only [pitchCost,echoCost] at s ⊢
  omega

theorem quarterBeat.two
    (q : quarterBeat B a N) (r : markRun R x B)
    (u : omitAt R x a b) (v : omitAt R x a c) (w : omitAt R x b c) (g : recursTwenty x B) :
    2 ≤ pitchCost B N b + pitchCost B N c + echoCost B N b c ∧
    (pitchCost B N b + pitchCost B N c + echoCost B N b c = 2 →
       echoCost B N b c = 0 ∧ pitchCost B N b + pitchCost B N c = 2) := by
  have := q.price r u v w g
  omega
end Frontier

end Xinghan.Plane
