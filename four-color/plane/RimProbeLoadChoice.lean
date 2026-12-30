import RimProbeLoadShift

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

def noFloat (R : V → V → Prop) (S : Finset V) (x : V) (p : Fin 5 → V)
    (f : V → Hue) (l r : Hue) : Prop :=
  ∀ v ∈ S.erase x, Two f l r v → ∃ i, Link (omitAt R x) f l r v (p i)

lemma noFloat.meets (t : noFloat R S x p f l r₀) : rimMeets R S x p f l r₀ := by
  rintro D h ⟨v,r,s⟩
  obtain ⟨i,k⟩ := t v r (h.inside s)
  exact ⟨i,h.follows s k⟩

variable [Fintype V]

theorem FullFan.some_step (h : FullFan R x p) (z : CriticalNet R S) :
    ∃ f ∈ holes R x, ∃ g ∈ holes R x, f ∘ p = lockB ∧ g ∘ p = stepWord ∧
      ∀ v, keepsLast (f v) (g v) := by
  have a := h.first_positive z
  have b : ringShift p 0 = p := funext fun k => congrArg p (zero_add k)
  rw [oneMark,b,pentCount,weightAt,Int.natCast_pos,Finset.card_pos] at a
  obtain ⟨f,y⟩ := a
  simp only [Finset.mem_filter] at y
  obtain ⟨u,m⟩ := y
  have d : pentExit (omitAt R x) p = 0 :=
    le_antisymm (le_of_not_gt (mt (h.exit_total z.simple).mpr z.failure))
      (Finset.sum_nonneg (fun i _ => pair_bound _ _ i))
  obtain ⟨g,r,t,v⟩ := ((h.as_cap z).sealed d).preserve_two u m
  exact ⟨f,u,g,r,m,t,v⟩

theorem FullFan.float_choice (h : FullFan R x p) (z : CriticalNet R S)
    (u : f ∈ holes R x) (r : g ∈ holes R x)
    (s : f ∘ p = lockB) (t : g ∘ p = stepWord) (v : ∀ y, keepsLast (f y) (g y)) :
    ¬noFloat R S x p f q0 q1 ∨ ¬noFloat R S x p f q2 q3 ∨
    ¬noFloat R S x p f q0 q2 ∨ ¬noFloat R S x p f q1 q2 ∨
    ¬noFloat R S x p g q0 q3 ∨ ¬noFloat R S x p g q1 q3 := by
  by_contra! bad
  obtain ⟨a,b,c,d,e,l⟩ := bad
  exact h.six_obstruction z u r s t v a.meets b.meets c.meets d.meets e.meets l.meets

end Frontier

end Xinghan.Plane
