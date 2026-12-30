import RimProbeEvenBound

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

omit [Fintype V] in
lemma pairCost.rename (R : V → V → Prop) (S : Finset V) (f : V → Hue)
    (σ : Hue ≃ Hue) (l r : Hue) :
    pairCost R S (σ.symm ∘ f) l r = pairCost R S f (σ l) (σ r) := by
  have w : bothSites S (σ.symm ∘ f) l r = bothSites S f (σ l) (σ r) := by
    ext i
    simp only [bothSites,Finset.mem_filter,Two,comp_apply,Equiv.symm_apply_eq]
  rw [pairCost,pairCost,w]

theorem FullFan.pulse_inequality (h : FullFan R x p) (z : CriticalNet R S)
    (u : f ∈ holes R x) (v : g ∈ holes R x) (l : f ∘ p = lockB) (t : pulse f g x) :
    10 ≤ pairCost R (S.erase x) f q0 q2 + pairCost R (S.erase x) f q1 q2 +
      pairCost R (S.erase x) g q3 q2 + pairCost R (S.erase x) g q0 q2 := by
  have e (i) (y : i ∈ S.erase x) : keepsLast (f i) ((backName.symm ∘ g) i) := by
    simp only [keepsLast,comp_apply,Equiv.symm_apply_eq]
    exact t i (Finset.mem_erase.mp y).1
  have j : backName.symm ∘ g ∈ holes R x := rim_rows.mpr
    (fun _ _ i => backName.symm.injective.ne (rim_rows.mp v i))
  have b := cross_mix f (backName.symm ∘ g) R _ (off_pair u) (off_pair j) e
  rw [pairCost.rename,pairCost.rename] at b
  have a := h.cross_bound z l
  change 10 ≤ pairCost R (S.erase x) f q0 q2 + pairCost R (S.erase x) f q1 q2 +
      pairCost R (S.erase x) g (backName q0) (backName q3) +
      pairCost R (S.erase x) g (backName q1) (backName q3)
  omega

omit [Fintype V] in
theorem pairCost.reverse (R : V → V → Prop) (S : Finset V) (f : V → Hue) (l r : Hue) :
    pairCost R S f l r = pairCost R S f r l := by
  have w : bothSites S f l r = bothSites S f r l := by
    ext i
    simp only [bothSites,Finset.mem_filter,Two,or_comm]
  rw [pairCost,pairCost,w]

theorem FullFan.costs_tight
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ) :
    pairCost R (S.erase x) (B n) q0 q2 = room02 x B n ∧
    pairCost R (S.erase x) (B n) q1 q2 = 2 ∧
    pairCost R (S.erase x) (B (n+1)) q2 q3 = 2 := by
  have l := (h.rotate_five (tickAt (loopTick n))).pulse_inequality z.toCriticalNet
    (orbit_mem.mp (b n).1).1 (orbit_mem.mp (b (n+1)).1).1
    (funext (orbit_mem.mp (b n).1).2.1) (b n).2
  rw [pairCost.reverse _ _ _ q3 q2] at l
  have a := (h.bound_sides z k c d b n).1
  have y := (h.bound_sides z k c d b (n+1)).2
  have v := h.bound_middle z k c d b n
  have w := h.bound_middle z k c d b (n+1)
  have i : room02 x B n + room02 x B (n+1) = 6 := by
    rw [room02,room02,h.rests_alternate z k d b c n]
    split_ifs <;> omega
  omega
end Frontier

end Xinghan.Plane
