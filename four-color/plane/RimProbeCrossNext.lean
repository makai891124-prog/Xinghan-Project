import RimProbeCrossChoice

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

theorem FullFan.neighbour_sixes (h : FullFan R x p) (z : MaximalNet R S)
    (m : (friends R S (p i)).card = 6) (w : (friends R S (p (i+1))).card = 6) :
    2880 ≤ (holes R x).card := by
  by_contra! n
  have l := h.rotate_five i
  obtain ⟨q,k⟩ := l.all_joints z
  obtain ⟨f,u,g,r,s,t,v⟩ := l.some_step z.toCriticalNet
  exact l.first_readers z.toCriticalNet k u r s t v
    (l.read_at_six z k n (i:=1) w u)
    (l.read_at_six z k n (i:=0) (by rwa [ringShift,add_zero]) r)

theorem FullFan.any_two_sixes (h : FullFan R x p) (z : MaximalNet R S)
    (m : (friends R S (p i)).card = 6) (w : (friends R S (p j)).card = 6)
    (d : i ≠ j) : 2880 ≤ (holes R x).card := by
  have u : ∀ i j : Fin 5, i ≠ j → j = i+1 ∨ j = i+2 ∨ i = j+1 ∨ i = j+2 := by decide
  rcases u i j d with rfl|rfl|rfl|rfl
  · exact h.neighbour_sixes z m w
  · exact h.separated_sixes z m w
  · exact h.neighbour_sixes z w m
  exact h.separated_sixes z w m

end Frontier

end Xinghan.Plane
