import RimProbeLoadRoots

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

def rimNext (i j : Fin 5) := i+1 = j ∨ j+1 = i

theorem FullFan.near_link (h : FullFan R x p) (z : CriticalNet R S)
    (d : rimNext i j) : omitAt R x (p i) (p j) := by
  refine ⟨(z.simple.diff _ _ (h.spoke _)).symm,(z.simple.diff _ _ (h.spoke _)).symm,?_⟩
  rcases d with rfl|rfl
  · exact h.next_five _
  exact z.simple.back _ _ (h.next_five _)

theorem FullFan.root_step (h : FullFan R x p) (z : CriticalNet R S)
    (t : f ∘ p = w₁) {D : V → Prop} (s : Closed (omitAt R x) f l r₀ D)
    (q : D (p i)) (r : Two w₁ l r₀ j) (a : i = j ∨ rimNext i j) :
    D (p j) := by
  rcases a with rfl|a
  · exact q
  apply s.next q (.inl (h.near_link z a))
  change Two (f ∘ p) _ _ j
  rwa [t]

theorem FullFan.one_root (h : FullFan R x p) (z : CriticalNet R S)
    (t : f ∘ p = w₁) (e : rimMeets R S x p f l r₀)
    (m : Two w₁ l r₀ i) (u : ∀ j, Two w₁ l r₀ j → j = i ∨ rimNext j i) :
    pairCost R (S.erase x) f l r₀ ≤ 2 := by
  have b : heldBy R S x f l r₀ {p i} := by
    intro D s g
    obtain ⟨j,y⟩ := e D s g
    have d : Two (f ∘ p) l r₀ j := s.inside y
    rw [t] at d
    exact ⟨p i,Finset.mem_singleton_self _,h.root_step z t s y m (u j d)⟩
  simpa using pair_bound_by z b

end Frontier

end Xinghan.Plane
