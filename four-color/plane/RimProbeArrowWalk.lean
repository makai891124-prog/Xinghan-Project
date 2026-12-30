import RimProbeArrowHeight

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Relation Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b : V} {p q y : Fin 5 → V} {S : Finset V}
variable {F H B : ℕ → V → Hue} {n : ℕ} {β : Fin 5 → Bool}
variable {A : Time → V → Bool → Hue}
variable {u v w : SlotLit V} {i j : Time} {s d : Bool}

def movedLit (A : Time → V → Bool → Hue) (u : SlotLit V) :=
  readLit A u ≠ readLit A (flipLit u)

lemma Coiled.moved_endpoints (h : Coiled R x A) (e : onGrid R x A u v) :
    movedLit A u ∧ movedLit A v := by
  have r : movedLit A u ∧ movedLit A (flipLit v) :=
    e.elim (fun m => h.moves m) (fun m => (h.moves m).symm)
  rw [movedLit,movedLit,flipLit.twice] at r
  exact ⟨r.1,r.2.symm⟩

inductive ArrowWalk (R : V → V → Prop) (x : V) (A : Time → V → Bool → Hue) (u : SlotLit V) :
    SlotLit V → ℤ → ℕ → Prop where
  | start : ArrowWalk R x A u u 0 0
  | extend {v w : SlotLit V} {j k : ℤ} {m : ℕ}
      (a : ArrowWalk R x A u v j m) (e : onGrid R x A v w)
      (c : movedLit A v ∧ movedLit A w)
      (l : -1 ≤ k) (r : k ≤ 1) (b : (litHeight w - litHeight v - k) % 20 = 0) :
      ArrowWalk R x A u w (j+k) (m + k.natAbs)

lemma Coiled.lift_path (h : Coiled R x A) (e : ReflTransGen (onGrid R x A) u v) :
    ∃ j m, ArrowWalk R x A u v j m := by
  induction e with
  | refl => exact ⟨_,_,.start⟩
  | tail _ r ih =>
    obtain ⟨j,m,a⟩ := ih
    obtain ⟨k,l,q,t⟩ := h.short_step r
    exact ⟨_,_,a.extend r (h.moved_endpoints r) l q t⟩

lemma ArrowWalk.charge {k : ℤ} (e : ArrowWalk R x A u v k n) :
    (litHeight v - litHeight u - k) % 20 = 0 ∧ k.natAbs ≤ n := by
  induction e with
  | start => simp
  | extend _ _ _ _ _ _ ih => omega

theorem ArrowWalk.odd {k : ℤ} (e : ArrowWalk R x A u (flipLit u) k n) :
    (∃ j : ℤ, k = 10 * (2*j + 1)) ∧ 10 ≤ n := by
  have p := e.charge
  have l := litHeight.opposite u
  refine ⟨⟨k / 20,?_⟩,?_⟩ <;> omega
end Frontier

end Xinghan.Plane
