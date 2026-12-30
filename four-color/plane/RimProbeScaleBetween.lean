import RimProbeDuoTotals

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable {U W : Fin 5 → Finset V} {i j : Fin 5} {A D : Finset V}

variable [Fintype V]

theorem FullFan.between_fives (h : FullFan R x p) (z : MaximalNet R S)
    (i : Fin 5) (l : (friends R S (p (i-1))).card = 5)
    (r : (friends R S (p (i+1))).card = 5) :
    7 ≤ (friends R S (p i)).card := by
  have y := at_least_five z.toCriticalNet (z.names _ _ (h.spoke i)).2
  have w : (friends R S (p i)).card ≠ 5 := by
    intro e
    apply h.no_triple_five z (i-1) l
    · rwa [sub_add_cancel]
    rwa [show i-1+2=i+1 by rw [show (2:Fin 5)=1+1 by rfl,←add_assoc,sub_add_cancel]]
  by_contra! t
  have m : (friends R S (p i)).card = 6 := by omega
  obtain ⟨q,k⟩ := h.all_joints z
  obtain ⟨v,d⟩ := extra_point h z k (show 5 < (friends R S (p i)).card by omega)
  have b := d.six_fan h z k m
  exact b.no_three_at z 5 r (h.card z.toCriticalNet) l

theorem FullFan.two_high_or_few (h : FullFan R x p) (z : MaximalNet R S)
    (l : (friends R S (p 0)).card = 5)
    (m : (friends R S (p 1)).card = 5)
    (r : (friends R S (p 3)).card = 5) :
    7 ≤ (friends R S (p 2)).card ∧ 7 ≤ (friends R S (p 4)).card :=
  ⟨h.between_fives z 2 m r,h.between_fives z 4 r l⟩
end Frontier

end Xinghan.Plane
