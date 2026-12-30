import RimProbeClockColumn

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

def fixedHue (x : V) (f g : V → Hue) (c₀ : Hue) :=
  ∀ v, v ≠ x → (f v = c₀ ↔ g v = c₀)

def guarded (T : Tables V) (p y : Fin 5 → V) (x : V)
    (f : V → Hue) (i : Fin 5) (c₀ : Hue) :=
  ∃ g ∈ T, f ≠ g ∧ f x = g x ∧ f ∘ p = g ∘ p ∧
    (∀ j, j ≠ i → f (y j) = g (y j)) ∧ ∀ v, f v = c₀ ↔ g v = c₀

variable [Fintype V]

theorem FullFan.guard_site (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (u : f ∈ holes R x) (e : f ∘ p = w₁) (a : l ≠ r₀)
    (d : ¬noFloat R S x p f l r₀) (m : shield w₁ l r₀ i) (b : l ≠ c₀) (b' : r₀ ≠ c₀) :
    guarded (holes R x) p (afterJoint q) x f i c₀ := by
  unfold noFloat at d
  push Not at d
  obtain ⟨v,c,t,y⟩ := d
  have g := component_closed (omitAt R x) f l r₀ v
  refine ⟨_,rim_rows.mpr (swap_proper (rim_rows.mp u) g),?_,
    (paint_out (link_blank (Finset.mem_erase.mp c).1)).symm,
    funext fun j => (paint_out (y j)).symm,(fun j b => ?_),fun j => ?_⟩
  · intro r
    have w := congrFun r v
    rw [paint_in (Walk.start t)] at w
    rcases t with p|p
    · exact a (by simpa [p,Kempe.flip] using w)
    simp [p,Kempe.flip,a.symm] at w
  · exact (paint_out (h.away z e k y (i:=j+1)
      (by rw [add_sub_cancel_right];exact m j b))).symm
  by_cases e' : Link (omitAt R x) f l r₀ v j
  · rw [paint_in e']
    rcases g.inside e' with i|i
    · simp [Kempe.flip,i,b,b']
    simp [Kempe.flip,i,b,b',a.symm]
  rw [paint_out e']
end Frontier

end Xinghan.Plane
