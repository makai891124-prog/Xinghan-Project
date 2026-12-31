import RimProbeWeaveGlue

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}

variable {d₁ d₂ : S → Hue} {W : S → Prop} {F H B : Finset S}

variable {I : Finset Hue} {f g : S → Hue}

/-- A different optimization. The locations of the two faults are
    prescribed, the colours at those locations are not. This is
    useful when the marked edges are different. -/
structure edgeBest (R : V → V → Prop) (z t : S → Hue) (x y u v : S) : Prop where
  fst : soloPaint R z x y
  snd : soloPaint R t u v
  small : ∀ f g, soloPaint R f x y → soloPaint R g u v →
    (edits z t).card ≤ (edits f g).card

theorem edgeBest.obtain_pair (k : soloPaint R z x y) (l : soloPaint R t u v) :
    ∃ f g, edgeBest R f g x y u v := by
  let Q := fun n => ∃ f g, soloPaint R f x y ∧ soloPaint R g u v ∧ (edits f g).card = n
  have h : ∃ n, Q n := ⟨_,z,t,k,l,rfl⟩
  obtain ⟨f,g,b,c,d⟩ := Nat.find_spec h
  refine ⟨f,g,b,c,?_⟩
  intro a e r s
  rw [d]
  exact Nat.find_min' h ⟨a,e,r,s,rfl⟩

lemma edgeBest.fixed (p : edgeBest R z t x y u v) : closestSolo R z t x y u v :=
  ⟨p.fst,p.snd,fun f g b c _ _ => p.small f g b c⟩

lemma edgeBest.mirror (p : edgeBest R z t x y u v) : edgeBest R t z u v x y := by
  refine ⟨p.snd,p.fst,?_⟩
  intro r s b c
  rw [edits.swap z t,edits.swap s r]
  exact p.small _ _ c b
end Frontier

end Xinghan.Plane
