import RimProbeClockInside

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

open Xinghan.Ten
variable {J : V → Stamp} {A : Time → V → Hue}

variable {B : ℕ → V → Hue}
variable {c₀ : Hue}

lemma agree_move {u : V → Hue} (a : pulse f g x) (c : pulse f u x) :
    agreeTwo g u x :=
  fun v n => ⟨(a v n).1.symm.trans (c v n).1,(a v n).2.symm.trans (c v n).2⟩

variable [Fintype V]

theorem FullFan.guarded_step (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) {t : Time}
    (m : f ∈ timed (holes R x) p (afterJoint q) β t) :
    ∃ g ∈ timed (holes R x) p (afterJoint q) β (t+1), pulse f g x ∧
      ((∃ i, guarded (holes R x) p (afterJoint q) x f i q3) ∨
       (∃ i, guarded (holes R x) p (afterJoint q) x g i q1)) := by
  let H := h.joint_views z k
  obtain ⟨a,c,_⟩ := orbit_mem.mp m
  have w : f ∘ ringShift p (tickAt t) = lockB := funext c
  obtain ⟨g,r,o,l⟩ := (H.sealed _).preserve_two a w
  refine ⟨backName ∘ g,?_,fun v _ => ?_,?_⟩
  · rw [timed,tick_step,beat_step]
    exact H.step_bits m r o l
  · exact (by unfold keepsLast;decide : ∀ a b : Hue, keepsLast a b →
      (a = q2 ↔ backName b = q1) ∧ (a = q3 ↔ backName b = q2)) _ _ (l v)
  rcases (h.rotate_five _).guard_pair z (joint_shift k _) a r w o l with
    ⟨i,_,e⟩|⟨i,_,e⟩
  · exact .inl ⟨_,e.shift⟩
  exact .inr ⟨_,e.shift.rename backName ((H.sealed (tickAt t)).rename _)⟩

theorem FullFan.force_move (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ)
    (m : g ∈ timed (holes R x) p (afterJoint q) β (loopTick (n+1)))
    (a : pulse (B n) g x) : sameAway x g (B (n+1)) := by
  rcases h.column z k d b (n+1) m with r|r
  · exfalso
    apply h.no_ten_offset z b (n+1)
    intro v w
    rw [← r v w]
    exact agree_move a (b n).2 v w
  exact r
end Frontier

end Xinghan.Plane
