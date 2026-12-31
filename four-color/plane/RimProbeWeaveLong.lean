import RimProbeWeaveClose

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

/-- Every component of every equally small split arrangement must touch
    both kinds of exclusive sites, unless one can finish the colouring. -/
theorem closestSolo.boundary (m : Neighbours R) (s : CoversNames R S)
    (p : closestSolo R z t x y x y) (a : z x ≠ t x)
    (b : z x ∉ I ∨ t x ∉ I) (k : panelFill R z I f) (l : panelFill R t I g)
    (d : (splitCost z t I f g).card ≤ (splitCost z t I z t).card)
    (q : shutIn R F (splitCost z t I f g)) : CanUse R Quad ∨ touchesBoth R z t I F := by
  rcases p.move m s a b k l d with r|⟨r,u,_⟩
  · exact .inl r
  have v : ¬(z x ∈ I ∧ t x ∈ I) := by tauto
  have e : x ∉ F := fun w => v (splitCost.mem.mp (q.2.1 w)).1
  have h : y ∉ F := by
    intro w
    have c := (splitCost.mem.mp (q.2.1 w)).1
    rw [←p.fst.equal,←p.snd.equal] at c
    exact v c
  exact .inr (k.contacts m l q e h r u)

lemma shutIn.all (R : V → V → Prop) (b : F.Nonempty) : shutIn R F F :=
  ⟨b,Finset.Subset.refl _,fun _ _ _ h _ => h⟩
end Frontier

end Xinghan.Plane
