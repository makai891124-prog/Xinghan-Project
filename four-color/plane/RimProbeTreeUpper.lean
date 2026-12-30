import RimProbeTreeFlow

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}
variable {N m j : ℕ} {i : Fin 5}

variable {E : V → V → Prop} {F : V → Prop} {A D : Finset V}
variable {P : V × V → Prop}


variable [Fintype V]

theorem FullFan.pass_upper

    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (u : ¬rests x B n) :
    edgeEnds R (recolouredSet S x (B n) (B (n+10))) + 2 ≤
    2*(recolouredSet S x (B n) (B (n+10))).card := by
  let r := tickAt (loopTick n)
  let p₁ := ringShift p r
  have q₁ := h.rotate_five r
  have l : B n ∘ p₁ = lockB := funext (orbit_mem.mp (b n).1).2.1
  let J := recolouredSet S x (B n) (B (n+10))
  let W := bothSites (S.erase x) (B n) q0 q2
  have D : heldBy R S x (B n) q0 q2 (insert (p₁ 2) J) := by
    rintro W w ⟨v₀,y,t⟩
    by_cases j : ∃ i, W (p i)
    · obtain ⟨i,o⟩ := j
      have m : W (p₁ (i-r)) := by simpa only [p₁,ringShift,show r+(i-r)=i by simp] using o
      have s : Two (B n ∘ p₁) q0 q2 (i-r) := w.inside m
      rw [l] at s
      have y := (by unfold Two rimNext;decide :
        ∀ j, Two lockB q0 q2 j → j = 2 ∨ rimNext j 2) _ s
      exact ⟨_,Finset.mem_insert_self _ _,q₁.root_step z.toCriticalNet l w m (.inr rfl) y⟩
    have e (i) : ¬Link (omitAt R x) (B n) q0 q2 v₀ (p i) :=
      fun r => j ⟨i,w.follows t r⟩
    obtain ⟨_,f,_⟩ := h.shielded_pair z k c d b (Finset.mem_erase.mp y).1
      (by decide : q0 ≠ q2) (w.inside t) (i:=4) (by unfold shield Two;decide) e
    exact ⟨v₀,Finset.mem_insert_of_mem (recolouredSet.mem.mpr
      ⟨f.1,(Finset.mem_erase.mp y).2,f.2⟩),t⟩
  have e : insert (p₁ 2) J ⊆ W := by
    apply Finset.insert_subset
    · have m := q₁.spoke 2
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨(z.simple.diff _ _ m).symm,(z.names _ _ m).2⟩,
        .inr (show B n (p₁ 2) = q2 from congrFun l 2)⟩
    intro v a
    obtain ⟨y,o,t⟩ := recolouredSet.mem.mp a
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨y,o⟩,(h.move_band z k c d b u).inside ⟨y,t⟩⟩
  have i : p₁ 2 ∉ J := fun w => (recolouredSet.mem.mp w).2.2 (b.ten_rim (r+2) n).1
  have w := edgeEnds_grow z.simple e (D.grows z.toCriticalNet e)
  rw [edgeEnds_insert z.simple i,Finset.card_insert_of_notMem i] at w
  have v := (h.costs_tight z k c d b n).1
  simp [room02,u] at v
  change 2*(W.card:ℤ) - edgeEnds R W = 4 at v
  change edgeEnds R J + 2 ≤ 2*J.card
  omega
end Frontier

end Xinghan.Plane
