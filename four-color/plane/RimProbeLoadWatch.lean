import RimProbeLoadChoice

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

def watches (w : Fin 5 → Hue) (l r : Hue) (i : Fin 5) :=
  (Two w l r (i-1) ∨ Two w l r i) ∧ (Two w l r i ∨ Two w l r (i+1))

theorem FullFan.away (h : FullFan R x p) (z : CriticalNet R S)
    (d : f ∘ p = w₁) (k : ∀ j, JointAt p R x j (q j))
    (r : ∀ j, ¬Link (omitAt R x) f l r₀ v (p j))
    (s : Two w₁ l r₀ (i-1) ∨ Two w₁ l r₀ i) :
    ¬Link (omitAt R x) f l r₀ v (q i) := by
  intro path
  rw [← d] at s
  have y (j) : omitAt R x (p j) (q i) ↔ R (p j) (q i) :=
    ⟨fun b => b.2.2,fun b => ⟨(z.simple.diff _ _ (h.spoke _)).symm,(k _).2,b⟩⟩
  rcases s with t|t
  · exact r (i-1) (path.step (.inr ((y _).mpr (k i).1.1)) t)
  exact r i (path.step (.inr ((y _).mpr (k i).1.2)) t)

def readsTwo (R : V → V → Prop) (x : V) (p q : Fin 5 → V)
    (f : V → Hue) (i : Fin 5) [Fintype V] :=
  ∀ g ∈ holes R x, f ∘ p = g ∘ p → f x = g x →
    f (q i) = g (q i) → f (q (i+1)) = g (q (i+1)) → f = g

variable [Fintype V]

theorem FullFan.detect (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (u : f ∈ holes R x) (d : f ∘ p = w₁) (a : l ≠ r₀)
    (m : watches w₁ l r₀ i) (n : readsTwo R x p q f i) :
    noFloat R S x p f l r₀ := by
  intro v c t
  by_contra j
  have e : ∀ j, ¬Link (omitAt R x) f l r₀ v (p j) := fun i w => j ⟨i,w⟩
  have b := h.away z d k e m.1
  have y := h.away z d k e (i:=i+1) (by rw [add_sub_cancel_right];exact m.2)
  have g := component_closed (omitAt R x) f l r₀ v
  have r := n _ (rim_rows.mpr (swap_proper (rim_rows.mp u) g))
    (funext fun i => (paint_out (e i)).symm) (paint_out (link_blank (Finset.mem_erase.mp c).1)).symm
    (paint_out b).symm (paint_out y).symm
  have w := congrFun r v
  rw [paint_in (Walk.start t)] at w
  rcases t with p|p
  · exact a (by simpa [p,Kempe.flip] using w)
  simp [p,Kempe.flip,a.symm] at w

end Frontier

end Xinghan.Plane
