import RimProbeTripleAll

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

variable {t : Time} {b₀ : Hue}

variable [Fintype V]

variable {d : ℕ} {N : ℕ → Fin 3 → V → Hue} {u₁ u₂ u₃ : Fin 3}

variable {π : Fin 3 → Fin 3}

variable (A₃ : ThreeTrack R x p q β N)

include A₃

theorem ThreeTrack.forward
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (n : ℕ) (l : sameInk N x n q2 u₁ u₂) :
    sameInk N x (n+2) q2 u₁ u₂ :=
  (A₃.sync h z k (n+1) _ _).2.mp
    (A₃.repeat_next h z k c n ((A₃.sync h z k n _ _).1.mp l))

theorem ThreeTrack.dichotomy
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (n : ℕ) : (∀ i, soloInk N x n i) ∨ allInk N x n q2 := by
  by_cases d : ∀ i, soloInk N x n i
  · exact .inl d
  unfold soloInk at d
  push Not at d
  obtain ⟨i,j,l,r⟩ := d
  obtain ⟨σ,a,b,e⟩ := A₃.tracks h z k
  have w (m : ℕ) : sameInk N x (n+2*m) q2 i j := by
    induction m with
    | zero => simpa using l
    | succ m ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact A₃.forward h z k c _ ih
  have u : sameInk N x (n+10) q2 i j := w 5
  unfold sameInk at u
  rw [e,e] at u
  exact .inr (allInk.around a b r l u)

theorem ThreeTrack.two_fixed
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β) :
    ∃ n, allInk N x n q1 ∧ allInk N x n q3 := by
  have m : ∃ t : ℕ, ∀ i, soloInk N x (t+1) i := by
    rcases A₃.dichotomy h z k c 1 with a|a
    · exact ⟨0,a⟩
    exact ⟨1,fun i j d => A₃.identify h z k _ ((A₃.sync h z k 1 _ _).1.mp (a i j)) d⟩
  obtain ⟨n,d⟩ := m
  have a : allInk N x (n+1) q1 := by
    apply allInk.mates
    intro i
    obtain ⟨j,w,y,_⟩ := (A₃.both h z k c n (d i)).1
    exact ⟨j,w.diff,y⟩
  exact ⟨n+1,a,fun i j => A₃.repeat_next h z k c n (a i j)⟩
end Frontier

end Xinghan.Plane
