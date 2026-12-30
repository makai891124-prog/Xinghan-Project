import RimProbeDialSignal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

variable {γ δ η : Fin 5 → Bool}

open Xinghan.Ten
variable {J : V → Stamp} {A : Time → V → Hue}

lemma tight_pair (c : ∀ t, pulse (A t) (A (t+1)) x)
    (u : a ≠ x) (v : b ≠ x) (k : ∀ t, A t a ≠ A t b) :
    Ten.Pair (tickSet A a) (tickSet A b) := by
  constructor
  · exact fun i d e => k i (Eq.trans d (Eq.symm e))
  intro i
  by_cases t : recent (tickSet A a) i
  · exact .inl t
  exact .inr (Classical.byContradiction fun w =>
    k (i+1) ((tick_missing c u i t).trans (tick_missing c v i w).symm))

variable [Fintype V]

theorem FullFan.no_ten_loop (h : FullFan R x p) (z : MaximalNet R S)
    (a : ∀ t, A t ∈ holes R x)
    (b : ∀ t, A t ∘ ringShift p (tickAt t) = lockB)
    (c : ∀ t, pulse (A t) (A (t+1)) x) : False := by
  apply h.ban_stamps z (J:=tickSet A) (fun _ v => ticks_are_spaced c v)
  · exact fun _ _ d => tight_pair c d.1 d.2.1 (fun t => rim_rows.mp (a t) d)
  intro i
  funext t
  have d : A t (p i) = lockB (i - tickAt t) := by
    simpa only [comp_apply,ringShift,show tickAt t+(i-tickAt t)=i by simp]
      using congrFun (b t) (i-tickAt t)
  apply propext
  rw [tickSet,d,tick_lookup]

end Frontier

end Xinghan.Plane
