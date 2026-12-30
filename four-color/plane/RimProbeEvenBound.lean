import RimProbeEvenAnchor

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

def room02 (x : V) (B : ℕ → V → Hue) (n : ℕ) : ℤ :=
  if rests x B n then 2 else 4

theorem FullFan.bound_sides
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ) :
    pairCost R (S.erase x) (B n) q1 q2 ≤ 2 ∧
    pairCost R (S.erase x) (B n) q2 q3 ≤ 2 := by
  have l := h.holds_pair z k c d b n (i:=3) (by decide : q1 ≠ q2)
    (by unfold shield Two;decide) (by decide)
  have r := h.holds_pair z k c d b n (i:=0) (by decide : q2 ≠ q3)
    (by unfold shield Two;decide) (by decide)
  have e := h.rotate_five (tickAt (loopTick n))
  have t : B n ∘ ringShift p (tickAt (loopTick n)) = lockB := funext (orbit_mem.mp (b n).1).2.1
  have u := (orbit_mem.mp (b n).1).1
  exact ⟨e.two_unique z.toCriticalNet u t l.meets (i:=0) (j:=2) (by decide) (by decide) (by decide),
    e.two_unique z.toCriticalNet u t r.meets (i:=2) (j:=4) (by decide) (by decide) (by decide)⟩

theorem FullFan.bound_middle
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ) :
    pairCost R (S.erase x) (B n) q0 q2 ≤ room02 x B n := by
  let r := tickAt (loopTick n)
  let p₁ := ringShift p r
  have q₁ := h.rotate_five r
  have l : B n ∘ p₁ = lockB := funext (orbit_mem.mp (b n).1).2.1
  obtain ⟨a,u,v⟩ : ∃ a, (rests x B n → a = p₁ 2) ∧
      (∀ w, movesOff x (B n) (B (n+10)) w → ¬rests x B n →
        Link (omitAt R x) (B n) q0 q2 w a) := by
    by_cases f : rests x B n
    · exact ⟨p₁ 2,fun _ => rfl,fun _ _ m => (m f).elim⟩
    obtain ⟨a,y,_⟩ := h.move_single z k c d b f
    exact ⟨a,fun i => (f i).elim,fun w e _ => (h.move_connected z k c d b f e a).mpr y⟩
  have D : heldBy R S x (B n) q0 q2 {p₁ 2,a} := by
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
    obtain ⟨m,f,_⟩ := h.shielded_pair z k c d b (Finset.mem_erase.mp y).1
      (by decide : q0 ≠ q2) (w.inside t) (i:=4) (by unfold shield Two;decide) e
    exact ⟨a,by simp,w.follows t (v _ f m)⟩
  have t := pair_bound_by z.toCriticalNet D
  unfold room02
  split
  · rename_i i
    simpa [u i] using t
  have y := Finset.card_insert_le (p₁ 2) ({a} : Finset V)
  rw [Finset.card_singleton] at y
  omega
end Frontier

end Xinghan.Plane
