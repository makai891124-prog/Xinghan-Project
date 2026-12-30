import RimProbePocket

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}
variable {w₀ : Fin 10 → V}
variable {p : Fin 5 → V}
variable {r : Fin 10}

def smallMouth (w : Fin 10 → V) (p : Fin 5 → V) (r : Fin 10) :=
  fourSlots (w 0) (p 0) (p 1) (w r)

lemma Petals.off (h : Petals R x p w₀) (i : Fin 10) (j : Fin 5) :
    w₀ i ≠ p j := fun e => h.disjoint i (e.symm ▸ petals_have x p j)

lemma Petals.band (h : Petals R x p w₀) (hr : Neighbours R)
    (v : r = 2 ∨ r = 4) (d : R (w₀ 0) (w₀ r)) : SquareBand R (smallMouth w₀ p r) := by
  have a : R (p 0) (w₀ 0) := (h.side _ _).mpr (.inr (.inr (.inr (.inl rfl))))
  have b : R (p 0) (p 1) := (h.side _ _).mpr (.inr (.inr (.inl rfl)))
  have c : R (p 1) (w₀ r) := by
    rcases v with rfl|rfl
    · exact (h.side _ _).mpr (.inr (.inr (.inr (.inl rfl))))
    · exact (h.side _ _).mpr (.inr (.inr (.inr (.inr (.inr rfl)))))
  exact ⟨hr.back _ _ a,b,c,hr.back _ _ d⟩

lemma Petals.mouth_inj (h : Petals R x p w₀) (hr : Neighbours R)
    (d : R (w₀ 0) (w₀ r)) : Injective (smallMouth w₀ p r) :=
  four_inj (h.off 0 0) (h.off 0 1) (hr.diff _ _ d) (h.inside.ne (by decide))
    (h.off r 0).symm (h.off r 1).symm

lemma Petals.near_contact (h : Petals R x p w₀) (t : w ∉ petalSet x p)
    (m : v ∈ petalSet x p) (e : R v w)
    (s : ∀ i, w = w₀ i → i ≠ 0 ∧ i < 4) : v = p 0 ∨ v = p 1 := by
  rcases petal_mem.mp m with rfl|⟨i,rfl⟩
  · exact (t (petal_mem.mpr (.inr ((h.centre _).mp e)))).elim
  have r : ∀ j : Fin 5, ((evenIdx j ≠ 0 ∧ evenIdx j < 4) ∨
      (oddIdx j ≠ 0 ∧ oddIdx j < 4) ∨ (evenIdx (j+1) ≠ 0 ∧ evenIdx (j+1) < 4)) →
      j = 0 ∨ j = 1 := by decide
  have o : ∀ j, w = p j → False :=
    fun j k => t (k.symm ▸ petals_have x p j)
  apply Or.imp (congrArg p) (congrArg p)
  apply r i
  rcases (h.side i _).mp e with y|g
  · exact (t (petal_mem.mpr (.inl y))).elim
  rcases g with y|y|y|y|y
  · exact (o _ y).elim
  · exact (o _ y).elim
  · exact .inl (s _ y)
  · exact .inr (.inl (s _ y))
  · exact .inr (.inr (s _ y))

end Frontier

end Xinghan.Plane
