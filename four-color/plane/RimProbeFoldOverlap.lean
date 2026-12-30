import RimProbeFoldBoard

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}

def markOverlap (R : V → V → Prop) (x : V) (U₀ : V → Stamp) :=
  ∃ a b, omitAt R x a b ∧ ∃ i, U₀ a i ∧ U₀ b i

lemma seenAtlas.stamp (k : seenAtlas R x U₀)
    (v : ∀ a b, R a b → R b a)
    (s : ∀ a b, omitAt R x a b → ∃ r, omitAt R x a r ∧ omitAt R x b r)
    (u : ¬markOverlap R x U₀) : stampedSides R x U₀ := by
  have d (a b) (w : omitAt R x a b) : SideMark (U₀ a) (U₀ b) :=
    k.side w (fun i y z => u ⟨a,b,w,i,y,z⟩)
  have e (a b) (w : omitAt R x a b) : SideMark (U₀ b) (U₀ a) :=
    d _ _ ⟨w.2.1,w.1,v _ _ w.2.2⟩
  intro a b m
  obtain ⟨c,p,q⟩ := s _ _ m
  exact ⟨U₀ c,d _ _ m,e _ _ m,d _ _ p,e _ _ p,d _ _ q,e _ _ q⟩

theorem DiskSum.mark_overlap (d : DiskSum R x p)
    (v : ∀ a b, R a b → R b a)
    (m : markedRim p U₀) (k : seenAtlas R x U₀) : markOverlap R x U₀ :=
  by_contra fun e => d.no_stamped m (k.stamp v d.sides e)

theorem FullFan.mark_overlap (h : FullFan R x p) (z : MaximalNet R S)
    (m : markedRim p U₀) (k : seenAtlas R x U₀) : markOverlap R x U₀ := by
  by_contra e
  refine h.no_stamped z m (k.stamp z.simple.back ?_ e)
  intro a b w
  obtain ⟨c,r,t⟩ := z.other w.2.2 x
  exact ⟨c,⟨w.1,t,r.1⟩,⟨w.2.1,t,r.2⟩⟩
end Frontier

end Xinghan.Plane
