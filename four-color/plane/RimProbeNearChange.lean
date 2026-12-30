import RimProbeNearSingle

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

def changeBit (β : Fin 5 → Bool) (i : Fin 5) := fun j => if j = i then !(β j) else β j

lemma changeBit_opp (β : Fin 5 → Bool) (i : Fin 5) :
    changeBit (oppositeBits β) i = oppositeBits (changeBit β i) := by
  funext j
  simp only [changeBit,oppositeBits]
  split <;> rfl

lemma changeBit_only (n : β ≠ γ) (e : ∀ j, j ≠ i → β j = γ j) : changeBit β i = γ := by
  have b : β i ≠ γ i := by
    intro a
    apply n
    exact funext fun j => if c : j = i then c.symm ▸ a else e j c
  funext j
  unfold changeBit
  split
  · next m =>
    subst j
    exact (by decide : ∀ a b : Bool, a ≠ b → (!a) = b) _ _ b
  exact e j ‹_›

theorem FullFan.one_step_bit (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (d : viewMass (holes R x) p (afterJoint q) β = 4)
    (m : nearby (holes R x) p (afterJoint q) x β i) :
    0 < viewMass (holes R x) p (afterJoint q) (changeBit β i) := by
  have l := h.joint_views z k
  obtain ⟨s,f,u,g,r,n,a,b,t⟩ := m
  have e : g ∘ ringShift p s = lockB := funext fun j =>
    (congrFun b (s+j)).symm.trans ((orbit_mem.mp u).2.1 j)
  obtain ⟨γ,w⟩ := l.record r e
  have v : β ≠ γ := by
    rintro rfl
    exact n (h.single_same z k d u w a)
  have c : changeBit β i = γ := by
    apply changeBit_only v
    intro j e
    exact sideHue_inj _ _ _ ((orbit_at u j).symm.trans ((t j e).trans (orbit_at w j)))
  rw [c,← l.mass s,Int.natCast_pos]
  exact Finset.card_pos.mpr ⟨_,w⟩

end Frontier

end Xinghan.Plane
