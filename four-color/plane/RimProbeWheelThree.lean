import RimProbeWheelTurn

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

def arcPair (B : ℕ → V → Hue) (b c : V) (N j : ℕ) :=
  arcPitch B b N j + arcPitch B c N j

theorem quarterBeat.charge
    (q : quarterBeat B a N) (r : markRun R x B)
    (u : omitAt R x a b) (v : omitAt R x a c) (w : omitAt R x b c) (j : ℕ) :
    1 ≤ arcPair B b c N j + arcPair B b c N (j+1) +
      arcPair B b c N (j+2) + arcEcho B b c N j := by
  by_contra! m
  have d (i) (s : arcPair B b c N i = 0) := q.pair r u v w s
  have p := d j (by omega)
  have l := d (j+1) (by omega)
  have t := d (j+2) (by omega)
  have k : arcEcho B b c N j = 1 := by
    unfold arcEcho
    apply ite_eq_left
    rcases p with p|p
    · exact .inl (p.echo r v.2.1 l t)
    exact .inr (p.echo r u.2.1 l.symm t.symm)
  omega

def pitchCost (B : ℕ → V → Hue) (N : ℕ) (b : V) :=
  ∑ j : Fin 5, arcPitch B b N j.val

def echoCost (B : ℕ → V → Hue) (N : ℕ) (b c : V) :=
  ∑ j : Fin 5, arcEcho B b c N j.val

lemma recursTwenty.pitch (g : recursTwenty x B) (m : b ≠ x) (k : Fin 5) :
    (∑ j : Fin 5, arcPitch B b N (j.val+k.val)) = pitchCost B N b := by
  unfold pitchCost
  apply Fintype.sum_equiv (Equiv.addRight k)
  intro j
  change arcPitch B b N _ = arcPitch B b N (j+k).val
  unfold arcPitch
  rw [g.same m (show (N+4*(j.val+k.val)+2)%20 = (N+4*(j+k).val+2)%20 by
    simp only [Fin.val_add]; omega)]
end Frontier

end Xinghan.Plane
