import RimProbeGridPigeon

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}
variable {I J H : Finset Hue} {r s : Hue}

/-- In a closest pair with distinct marks, the agreements cannot all
    lie in the two marked colours. -/
theorem closestSolo.away_marks (m : CriticalNet R S)
    (p : closestSolo R z t x y x y) (a : z x ≠ t x) :
    ∃ i, z i = t i ∧ t i ≠ z x ∧ t i ≠ t x := by
  by_contra w
  push Not at w
  let H : Finset Hue := {z x,t x}
  have f : z x ∈ H := Finset.mem_insert_self _ _
  have g : t x ∈ H := Finset.mem_insert.mpr (.inr (Finset.mem_singleton_self _))
  have h : H.card ≤ 2 := by
    have r := Finset.card_insert_le (z x) ({t x} : Finset Hue)
    simpa only [Finset.card_singleton] using r
  refine m.failure (gridPick.colour m.simple m.names p.fst p.snd f g ?_ (by omega))
  intro i
  by_contra! u
  have l : z i ≠ z x ∧ z i ≠ t x := by simpa [H] using u.1
  have r : t i ≠ z x ∧ t i ≠ t x := by simpa [H] using u.2
  let e := Equiv.swap (t i) (z i)
  have y : z x ≠ e (t x) := by
    rw [show e (t x) = t x from Equiv.swap_apply_of_ne_of_ne r.2.symm l.2.symm]
    exact a
  refine r.2 (w i (p.block_at a e.injective (fun d b => ?_) y (Equiv.swap_apply_left _ _)) r.1)
  by_cases z₀ : t d = z x
  · rw [z₀]
    exact Equiv.swap_apply_of_ne_of_ne r.1.symm l.1.symm
  rw [w d b z₀]
  exact Equiv.swap_apply_of_ne_of_ne r.2.symm l.2.symm

end Frontier

end Xinghan.Plane
