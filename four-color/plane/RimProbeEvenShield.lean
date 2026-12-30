import RimProbeMassWitness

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
lemma shield.moved {w : Fin 5 → Hue} (t : w ∘ (s + ·) = lockB)
    (l : shield lockB l₁ l₂ i) : shield w l₁ l₂ (s+i) := by
  intro j e
  have u : j-s ≠ i := fun a => e (by rw [←a];simp)
  have v := l _ u
  rw [←t] at v
  simpa only [Two,comp_apply,← add_assoc,show s+(j-s) = j by simp] using v

theorem FullFan.shielded_move
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (a₀ : a ≠ x) (t : l₁ ≠ l₂) (r : Two (B n) l₁ l₂ a)
    (m : shield lockB l₁ l₂ i)
    (e : ∀ j, ¬Link (omitAt R x) (B n) l₁ l₂ a (p j)) :
    sameAway x (Kempe.paint (B n) l₁ l₂ (Link (omitAt R x) (B n) l₁ l₂ a)) (B (n+10)) := by
  let U := Link (omitAt R x) (B n) l₁ l₂ a
  let F := Kempe.paint (B n) l₁ l₂ U
  let s := tickAt (loopTick n)
  have z₀ := z.toCriticalNet
  have y := h.joint_views z₀ k
  obtain ⟨l,w,_⟩ := orbit_mem.mp (b n).1
  have g : F ∈ holes R x := rim_rows.mpr
    (swap_proper (rim_rows.mp l) (component_closed _ _ _ _ _))
  have p₁ : F ∘ ringShift p s = lockB :=
    funext fun j => (paint_out (e _)).trans (w j)
  obtain ⟨γ,v⟩ := y.record g p₁
  have j := m.moved (show (B n ∘ p) ∘ (s + ·) = lockB from funext w)
  have t₁ : beatAt β (loopTick n) = γ := by
    by_contra l
    apply y.closed_beat c (loopTick n) (s+i)
    rw [changeBit_only l _]
    · exact y.positive v
    intro m d
    have no : ¬U (afterJoint q m) := h.away z₀ rfl k e (i:=m+1)
      (by rw [add_sub_cancel_right];exact j m d)
    have eq : F (afterJoint q m) = B n (afterJoint q m) := paint_out no
    exact sideHue_inj _ _ _ ((orbit_at (b n).1 m).symm.trans (eq.symm.trans (orbit_at v m)))
  subst γ
  exact (h.column z k d b n v).resolve_right fun j =>
    paint_changes t r (show U a from Walk.start r) (j a a₀)
end Frontier

end Xinghan.Plane
