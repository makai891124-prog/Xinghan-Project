import RimProbeTripleInk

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



variable {d : ℕ} {N : ℕ → Fin 3 → V → Hue} {u₁ u₂ u₃ : Fin 3}

variable {π : Fin 3 → Fin 3}

def soloInk (N : ℕ → Fin 3 → V → Hue) (x : V) (n : ℕ) (i : Fin 3) :=
  ∀ j, sameInk N x n q2 i j → i = j

lemma other_three : ∀ i j k a : Fin 3, i ≠ j → i ≠ k → j ≠ k → a ≠ i → a = j ∨ a = k :=
  by decide

lemma third_track : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide

variable [Fintype V] (A₃ : ThreeTrack R x p q β N)
include A₃

theorem ThreeTrack.both
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (n : ℕ) (w : soloInk N x (n+1) u₁) :
    neighbourRow N S x (n+1) u₁ q1 q3 ∧ neighbourRow N S x (n+1) u₁ q3 q1 := by
  constructor
  · refine (A₃.cross h z k c n u₁).resolve_left ?_
    rintro ⟨j,m,t,_⟩
    exact m.diff (w j ((A₃.sync h z k n _ _).2.mp t))
  refine (A₃.cross h z k c (n+1) u₁).resolve_right ?_
  rintro ⟨j,m,t,_⟩
  exact m.diff (w j ((A₃.sync h z k (n+1) _ _).1.mpr t))

theorem ThreeTrack.triangle (z : MaximalNet R S) (n : ℕ)
    (m : footprint S x (N n u₁) (N n u₂))
    (l : sameInk N x n q1 u₁ u₂) (r : sameInk N x n q3 u₁ u₃)
    (a : sameInk N x n q0 u₁ u₂) (b : sameInk N x n q0 u₁ u₃)
    (e : sameInk N x n q2 u₂ u₃) : False := by
  obtain ⟨v,t,w,f⟩ := m
  have z' (i : V) (d : i ≠ x) := ink_clash _ _ _ ⟨l i d,r i d,a i d,b i d,e i d⟩
  obtain ⟨s₁,s₂,s₃⟩ := (z' v w).resolve_left (fun t => f t.1)
  have k (j : V) (y : j ≠ x) (o : R v j) : N n u₁ j = q0 := by
    have d (i) : N n i v ≠ N n i j := rim_rows.mp (A₃.row n i) ⟨w,y,o⟩
    have m : N n u₁ j ≠ q2 := fun a => d u₁ (s₁.trans a.symm)
    obtain ⟨g,h⟩ := (z' j y).resolve_right (fun b => m b.1)
    exact ink_zero
      _ m (fun a => d u₂ (s₂.trans (a.symm.trans g))) (fun a => d u₃ (s₃.trans (a.symm.trans h)))
  obtain ⟨i,j,r₁,r₂,e₁,e₂,e₃⟩ := z.triangle_away t x
  exact rim_rows.mp (A₃.row n u₁) ⟨r₁,r₂,e₃⟩ ((k i r₁ e₁).trans (k j r₂ e₂).symm)
end Frontier

end Xinghan.Plane
