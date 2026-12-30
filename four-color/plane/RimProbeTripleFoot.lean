import RimProbeTripleSync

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

def footprint (S : Finset V) (x : V) (f g : V → Hue) :=
  ∃ v ∈ S, v ≠ x ∧ f v ≠ g v

def changedPair (T : Tables V) (S : Finset V) (p y : Fin 5 → V) (x : V)
    (f : V → Hue) (i : Fin 5) (c₀ b₀ : Hue) :=
  ∃ g ∈ T, footprint S x f g ∧ f ∘ p = g ∘ p ∧
    (∀ j, j ≠ i → f (y j) = g (y j)) ∧ fixedHue x f g c₀ ∧ fixedHue x f g b₀

variable [Fintype V]

theorem FullFan.pair_site (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (u : f ∈ holes R x) (e : f ∘ p = w₁) (a : l ≠ r₀)
    (d : ¬noFloat R S x p f l r₀) (m : shield w₁ l r₀ i) (b : l ≠ c₀) (b' : r₀ ≠ c₀)
    (l' : l ≠ b₀) (r' : r₀ ≠ b₀) :
    changedPair (holes R x) S p (afterJoint q) x f i c₀ b₀ := by
  unfold noFloat at d
  push Not at d
  obtain ⟨v,c,t,y⟩ := d
  have g := component_closed (omitAt R x) f l r₀ v
  have u₀ (a : Hue) (p₁ : l ≠ a) (p₂ : r₀ ≠ a) :
      fixedHue x f (Kempe.paint f l r₀ (Link (omitAt R x) f l r₀ v)) a := by
    intro j _
    by_cases e' : Link (omitAt R x) f l r₀ v j
    · rw [paint_in e']
      rcases g.inside e' with h|h
      · simp [Kempe.flip,h,p₁,p₂]
      simp [Kempe.flip,h,p₁,p₂,Ne.symm ‹l ≠ r₀›]
    rw [paint_out e']
  obtain ⟨m₁,m₂⟩ := Finset.mem_erase.mp c
  refine ⟨_,rim_rows.mpr (swap_proper (rim_rows.mp u) g),⟨v,m₂,m₁,?_⟩,
    funext fun j => (paint_out (y j)).symm,(fun j b => ?_),u₀ _ b b',u₀ _ l' r'⟩
  · rw [paint_in (Walk.start t)]
    rcases t with p|p
    · simpa [p,Kempe.flip] using a
    simp [p,Kempe.flip,a.symm]
  exact (paint_out (h.away z e k y (i:=j+1)
    (by rw [add_sub_cancel_right];exact m j b))).symm
end Frontier

end Xinghan.Plane
