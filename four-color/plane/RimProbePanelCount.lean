import RimProbePanelRead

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

variable {M : (Fin 5 → Bool) → ℤ}

variable [Fintype V]

def outsideRows (R : V → V → Prop) (x : V) (p q : Fin 5 → V) (β : Fin 5 → Bool) :=
  (orbitRows (holes R x) p (afterJoint q) 0 β).filter (only02 R x p)

lemma FullFan.out_le (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) (β : Fin 5 → Bool) :
    (outsideRows R x p q β).card ≤ (outsideRows R x p q (switchTwo β)).card := by
  apply Finset.card_le_card_of_injOn (outChange p)
  · intro f a
    obtain ⟨u,w⟩ := Finset.mem_filter.mp a
    exact Finset.mem_filter.mpr ⟨h.outChange_read z k u w,w.apply⟩
  intro f _ g _ e
  exact (outChange_back p f).symm.trans ((congrArg (outChange p) e).trans (outChange_back p g))

theorem FullFan.outer_equal (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) (β : Fin 5 → Bool) :
    (outsideRows R x p q β).card = (outsideRows R x p q (switchTwo β)).card := by
  have r := h.out_le z k (switchTwo β)
  rw [switch_twice] at r
  exact le_antisymm (h.out_le z k β) r

theorem FullFan.outer_sixty (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (u : f ∈ orbitRows (holes R x) p (afterJoint q) 0 β)
    (w : only02 R x p f)
    (m : (friends R S (p i)).card = 6) (l : i = 0 ∨ i = 2 ∨ i = 4) :
    5760 ≤ (holes R x).card := by
  have z' := z.toCriticalNet
  have a := h.joint_views z' k
  have b := h.outChange_read z' k u w
  by_contra! t
  have e := h.sign_cut z k t m (a.positive u) (a.positive b)
    (by rcases l with rfl|rfl|rfl <;> simp [switchTwo]; decide)
  rcases e with v|v
  · have r := congrFun v 1
    simp [switchTwo] at r
  have r := congrFun v 0
  simp [switchTwo,oppositeBits] at r
end Frontier

end Xinghan.Plane
