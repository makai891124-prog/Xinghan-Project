import RimProbeWheelPrice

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

variable {d : ℕ} [NeZero d] {u : Fin d → V}

lemma FullFan.next_any (h : FullFan R a u) (k : 2 ≤ d) (i : Fin d) :
    R (u i) (u (i+1)) := by
  have w : (i+1).val = (i.val+1)%d := by
    rw [Fin.val_add,show (1 : Fin d).val=1%d from rfl]
    rw [Nat.mod_eq_of_lt (by omega : 1 < d)]
  by_cases t : i.val+1 < d
  · exact h.step (w.trans (Nat.mod_eq_of_lt t)).symm
  have s : i.val+1=d := by omega
  exact h.close s (by rw [w,s,Nat.mod_self])

def pitchTotal (B : ℕ → V → Hue) (N : ℕ) (u : Fin d → V) :=
  ∑ i, pitchCost B N (u i)

def echoTotal (B : ℕ → V → Hue) (N : ℕ) (u : Fin d → V) :=
  ∑ i, echoCost B N (u i) (u (i+1))

def linkPrice (B : ℕ → V → Hue) (N : ℕ) (u : Fin d → V) (i : Fin d) :=
  pitchCost B N (u i) + pitchCost B N (u (i+1)) + echoCost B N (u i) (u (i+1))

lemma linkPrice.sum (B : ℕ → V → Hue) (N : ℕ) (u : Fin d → V) :
    (∑ i, linkPrice B N u i) = 2 * pitchTotal B N u + echoTotal B N u := by
  have e : (∑ i, pitchCost B N (u (i+1))) = pitchTotal B N u :=
    Fintype.sum_equiv (Equiv.addRight 1) _ (fun i => pitchCost B N (u i)) (fun _ => rfl)
  unfold linkPrice
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,e,two_mul]
  rfl
end Frontier

end Xinghan.Plane
