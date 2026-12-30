import RimProbeClockTwo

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

lemma reset_implies (a : resetAt f x q0 = resetAt g x q0) : sameAway x f g :=
  fun v e => by simpa only [resetAt,ite_eq_right e] using congrFun a v

lemma sameAway.same_two (a : sameAway x f g) : agreeTwo f g x :=
  fun v e => by rw [a _ e];exact ⟨Iff.rfl,Iff.rfl⟩

variable [Fintype V]

theorem FullFan.column (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ)
    (l : f ∈ timed (holes R x) p (afterJoint q) β (loopTick n)) :
    sameAway x f (B (n+10)) ∨ sameAway x f (B n) := by
  let O := timed (holes R x) p (afterJoint q) β (loopTick n)
  have u (g) (r : g ∈ O) : resetAt g x q0 ∈ O.filter (fun e => e x = q0) := by
    exact Finset.mem_filter.mpr ⟨h.reset_label z.toCriticalNet k r _,by simp [resetAt]⟩
  have a := (b (n+10)).1
  rw [loop_ten] at a
  have t := two_cover (h.two_rows z.toCriticalNet k _ d)
    (u _ a) (u _ (b n).1) (u _ l) (fun p => h.no_ten_offset z b n (reset_implies p).same_two)
  exact t.imp reset_implies reset_implies

theorem FullFan.twenty (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ) :
    sameAway x (B (n+20)) (B n) := by
  have u := (b (n+10+10)).1
  rw [loop_ten,loop_ten] at u
  rcases h.column z k d b n u with a|a
  · exact (h.no_ten_offset z b (n+10) a.same_two).elim
  exact a
end Frontier

end Xinghan.Plane
