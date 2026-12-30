import RimProbeNearFirst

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

variable [Fintype V]

lemma FullFan.single_label (h : FullFan R x p) (z : CriticalNet R S)
    (g : ∀ k, JointAt p R x k (q k)) (s : Fin 5) (a : Hue)
    (d : viewMass (holes R x) p (afterJoint q) β = 4) :
    ((orbitRows (holes R x) p (afterJoint q) s β).filter fun f => f x = a).card = 1 := by
  let O := orbitRows (holes R x) p (afterJoint q) s β
  have t : ∀ f ∈ O, ∀ c : Hue, resetAt f x c ∈ O := by
    intro f d c
    obtain ⟨a,b,e⟩ := orbit_mem.mp d
    apply orbit_mem.mpr
    refine ⟨rim_rows.mpr ?_,fun i => ?_,fun i => ?_⟩
    · intro i j k
      simpa only [resetAt,ite_eq_right k.1,ite_eq_right k.2.1] using (rim_rows.mp a) k
    · have w : p (s+i) ≠ x := (z.simple.diff _ _ (h.spoke _)).symm
      simpa only [resetAt,ite_eq_right w] using b i
    have w : afterJoint q (s+i) ≠ x := (g _).2
    simpa only [resetAt,ite_eq_right w] using e i
  have u := free_slot_four t
  rw [free_slot_equal t q0 a] at u
  have m : (O.card:ℤ) = 4 := ((h.joint_views z g).mass s β).trans d
  change (O.filter fun f => f x = a).card = 1
  have w : O.card = 4 := by exact_mod_cast m
  rw [u] at w
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (w.trans (Nat.mul_one 4).symm)

theorem FullFan.single_same (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) (d : viewMass (holes R x) p (afterJoint q) β = 4)
    (a : f ∈ orbitRows (holes R x) p (afterJoint q) s β)
    (b : g ∈ orbitRows (holes R x) p (afterJoint q) s β) (t : f x = g x) : f = g := by
  obtain ⟨j,e⟩ := Finset.card_eq_one.mp (h.single_label z k s (f x) d)
  have v : f = j := Finset.mem_singleton.mp (e ▸ Finset.mem_filter.mpr ⟨a,rfl⟩)
  have w : g = j := Finset.mem_singleton.mp (e ▸ Finset.mem_filter.mpr ⟨b,t.symm⟩)
  exact v.trans w.symm

end Frontier

end Xinghan.Plane
