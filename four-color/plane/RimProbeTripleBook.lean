import RimProbeTripleTrace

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

structure ThreeTrack (R : V → V → Prop) (x : V) (p q : Fin 5 → V)
    (β : Fin 5 → Bool) (N : ℕ → Fin 3 → V → Hue) : Prop where
  mem : ∀ n u, N n u ∈ clockRows R x p q β n
  inj : ∀ n, Injective (N n)
  cover : ∀ n f, f ∈ clockRows R x p q β n → ∃ u, N n u = f
  step : ∀ n u, N (n+1) u = clockMap R x p n (N n u)

theorem FullFan.three_track (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (r : viewMass (holes R x) p (afterJoint q) β = 12) :
    ∃ N, ThreeTrack R x p q β N := by
  have sz (n : ℕ) : (clockRows R x p q β n).card = 3 := by
    have a := h.clock_size z k β n
    omega
  let F := (Finset.equivFinOfCardEq (sz 0)).symm
  let B := fun n i => chronicle R x p (F i).val n
  have a (n) (i) : B n i ∈ clockRows R x p q β n := h.in_book z k (F i).property n
  have e (n) : Injective (B n) := by
    intro i j c
    exact F.injective (Subtype.ext (h.book_inj z k (F i).property (F j).property n c))
  refine ⟨B,a,e,fun n f g => ?_,fun _ _ => rfl⟩
  let D := fun i => (⟨B n i,a n i⟩ : ↥(clockRows R x p q β n))
  have l : Bijective D := (Fintype.bijective_iff_injective_and_card D).mpr
    ⟨fun _ _ v => e n (congrArg Subtype.val v),by rw [Fintype.card_fin,Fintype.card_coe,sz]⟩
  obtain ⟨i,y⟩ := l.2 ⟨f,g⟩
  exact ⟨i,congrArg Subtype.val y⟩
end Frontier

end Xinghan.Plane
