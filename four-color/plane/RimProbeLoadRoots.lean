import RimProbeLoadCap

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

variable [Fintype V]

def rimMeets (R : V → V → Prop) (S : Finset V) (x : V) (p : Fin 5 → V)
    (f : V → Hue) (l r : Hue) : Prop :=
  ∀ D : V → Prop, Closed (omitAt R x) f l r D →
    (∃ v ∈ S.erase x, D v) → ∃ i, D (p i)

theorem FullFan.rim_uses (h : FullFan R x p) (z : CriticalNet R S)
    (a : f ∈ holes R x) : Surjective (f ∘ p) := by
  have d : pentExit (omitAt R x) p = 0 :=
    le_antisymm (le_of_not_gt (mt (h.exit_total z.simple).mpr z.failure))
      (Finset.sum_nonneg (fun i _ => pair_bound _ _ i))
  exact ((h.as_cap z).sealed d).full f a

theorem FullFan.two_unique (h : FullFan R x p) (z : CriticalNet R S)
    (u : f ∈ holes R x) (t : f ∘ p = w₁)
    (e : rimMeets R S x p f l r₀) (a : l ≠ r₀)
    (m : ∀ k, w₁ k = l → k = i) (n : ∀ k, w₁ k = r₀ → k = j) :
    pairCost R (S.erase x) f l r₀ ≤ 2 := by
  have b : heldBy R S x f l r₀ {p i} := by
    intro D s g
    refine ⟨p i,Finset.mem_singleton_self _,?_⟩
    have c k : f (p k) = w₁ k := congrFun t k
    obtain ⟨k,y⟩ := e D s g
    rcases s.inside y with l₁|r
    · rwa [← m k ((c k).symm.trans l₁)]
    have perm := rim_rows.mpr (swap_proper (rim_rows.mp u) s)
    obtain ⟨d,q⟩ := h.rim_uses z perm r₀
    change Kempe.paint f l r₀ D (p d) = r₀ at q
    by_cases v : D (p d)
    · rcases s.inside v with t|w
      · rwa [← m d ((c d).symm.trans t)]
      rw [paint_in v,w] at q
      simp [Kempe.flip,a.symm,a] at q
    rw [paint_out v] at q
    have o := (n d ((c d).symm.trans q)).trans (n k ((c k).symm.trans r)).symm
    exact (v (o.symm ▸ y)).elim
  simpa using pair_bound_by z b

end Frontier

end Xinghan.Plane
