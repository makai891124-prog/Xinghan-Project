import RimProbeSideTwin

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable [Fintype V]
variable {s i j : Fin 5} {r l₁ l₂ : Hue}


def turnFan (p : Fin 5 → V) (i : Fin 5) := p (4-i)

omit [Fintype V] in
lemma FullFan.reflected (h : FullFan R x p) (v : Neighbours R) :
    FullFan R x (turnFan p) := by
  have u : FiveBand R (turnFan p) := by
    refine ⟨fun i j t => ?_,fun i => ?_⟩
    · exact (by decide : ∀ i j : Fin 5, 4-i=4-j → i=j) _ _ (h.inj t)
    rw [turnFan,turnFan,(by decide : ∀ i, 4-Canopy.nxt i = 4-i-1) i]
    exact v.back _ _ (h.prev_five _)
  refine ⟨u.apex (fun _ => h.spoke _),?_⟩
  intro i e
  obtain ⟨j,rfl⟩ := h.full i e
  exact ⟨4-j,by rw [turnFan,sub_sub_cancel]⟩

theorem FullFan.sides_reverse (h : FullFan R x p) (z : MaximalNet R S)
    (l : f ∘ p = lockB) (v : Proper (omitAt R x) f) :
    pairCost R (S.erase x) f q0 q3 + pairCost R (S.erase x) f q1 q2 = 6 := by
  let σ := Equiv.swap q1 q3
  have u : (σ.symm ∘ f) ∘ turnFan p = lockB := by
    funext i
    change σ.symm ((f ∘ p) (4-i)) = lockB i
    rw [l]
    exact (by decide : ∀ j : Fin 5, (Equiv.swap q1 q3).symm (lockB (4-j)) = lockB j) _
  have t := (h.reflected z.simple).sides z u (fun _ _ e => σ.symm.injective.ne (v e))
  rw [pairCost.rename,pairCost.rename] at t
  have a : σ q0 = q0 := by decide
  have b : σ q2 = q2 := by decide
  rw [a,b,show σ q1 = q3 by decide,show σ q3 = q1 by decide,
    pairCost.reverse _ _ _ q2 q1] at t
  exact t

theorem FullFan.opposite_sums (h : FullFan R x p) (z : MaximalNet R S)
    (u : f ∈ holes R x) (l : f ∘ p = lockB) :
    let C := pairCost R (S.erase x) f
    C q0 q1 + C q2 q3 = 6 ∧ C q0 q3 + C q1 q2 = 6 ∧ C q0 q2 + C q1 q3 = 4 := by
  have v := rim_rows.mp u
  have t := h.sides_reverse z l v
  refine ⟨h.sides z l v,t,?_⟩
  have m := cross_mix f f R (S.erase x) (off_pair u) (off_pair u) (fun _ _ => ⟨Iff.rfl,Iff.rfl⟩)
  have b := h.cross_exact z l v
  omega
end Frontier

end Xinghan.Plane
