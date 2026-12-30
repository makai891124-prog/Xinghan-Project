import RimProbeSpotShare

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

theorem FullFan.orbit_dvd [Fintype V] (h : FullFan R x p) (z : CriticalNet R S)
    (g : ∀ k, JointAt p R x k (q k)) (β : Fin 5 → Bool) :
    4 ∣ viewMass (holes R x) p (afterJoint q) β := by
  let O := orbitRows (holes R x) p (afterJoint q) 0 β
  have t : ∀ f ∈ O, ∀ c : Hue, resetAt f x c ∈ O := by
    intro f d c
    obtain ⟨a,b,e⟩ := orbit_mem.mp d
    apply orbit_mem.mpr
    refine ⟨rim_rows.mpr ?_,fun i => ?_,fun i => ?_⟩
    · intro i j k
      simpa only [resetAt,ite_eq_right k.1,ite_eq_right k.2.1] using (rim_rows.mp a) k
    · have w : p (0+i) ≠ x := (z.simple.diff _ _ (h.spoke _)).symm
      simpa only [resetAt,ite_eq_right w] using b i
    have w : afterJoint q (0+i) ≠ x := (g _).2
    simpa only [resetAt,ite_eq_right w] using e i
  have u := free_slot_four t
  change 4 ∣ (O.card:ℤ)
  rw [u,Nat.cast_mul,Nat.cast_ofNat]
  exact dvd_mul_right _ _

lemma double_mass (F : (Fin 5 → Bool) → ℤ) (h : ∀ β, F (oppositeBits β) = F β)
    (d : ∀ β, 4 ∣ F β) : 8 ∣ ∑ β, F β := by
  let G := fun β : Fin 5 → Bool => if β 0 = true then F β else 0
  have a : ∀ β, F β = G β + G (oppositeBits β) := by
    intro β
    unfold G
    rw [h]
    unfold oppositeBits
    cases β 0 <;> simp
  have e : 4 ∣ ∑ β, G β := by
    apply Finset.dvd_sum
    intro β _
    unfold G
    split
    · exact d _
    exact dvd_zero _
  have m := Finset.sum_congr (s₁ := Finset.univ) rfl (fun β _ => a β)
  rw [m,Finset.sum_add_distrib,sum_opposite G]
  omega

end Frontier

end Xinghan.Plane
