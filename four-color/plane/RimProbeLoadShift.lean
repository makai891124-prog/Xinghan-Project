import RimProbeLoadSeven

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

theorem SealedDisk.preserve_two (z : SealedDisk E p T)
    (d : f ∈ T) (b : f ∘ p = lockB) :
    ∃ g ∈ T, g ∘ p = stepWord ∧ ∀ v, keepsLast (f v) (g v) := by
  have a : twoPosts 2 4 lockB := by unfold twoPosts;decide
  have c : otherArc 2 4 (inSide (2:Fin 5) 4) := ⟨by decide,Or.inl rfl⟩
  have y := z.move a c (k:=0) (by unfold inSide;decide) rfl d b
  refine ⟨_,y.1,y.2.1.trans ?_,?_⟩
  · funext i
    unfold untilAt
    split
    · exact (by unfold inSide;decide :
        ∀ i : Fin 5, inSide 2 4 i → invert false (lockB i) = stepWord i) i ‹_›
    exact (by unfold inSide;decide :
        ∀ i : Fin 5, ¬inSide 2 4 i → lockB i = stepWord i) i ‹_›
  intro v
  let L := liftDisk (sameChain E (firstMap f)) p (fun i => inSide 2 4 i ∧ live (Fin 5) i)
  change keepsLast (f v) (untilAt false L f v)
  unfold untilAt
  split
  · next t =>
    obtain ⟨i,w,k⟩ := t
    have u : (f v).1 = false := (chain_value (p:=firstMap f) k).symm.trans
      ((congrArg Prod.fst (congrFun b i)).trans (c.off a w.1))
    exact (by unfold keepsLast;decide : ∀ t : Hue, t.1 = false →
      keepsLast t (invert false t)) _ u
  exact ⟨Iff.rfl,Iff.rfl⟩

end Frontier

end Xinghan.Plane
