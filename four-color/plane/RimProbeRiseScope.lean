import RimProbeRisePay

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

/-- The local change cannot jump straight from a gain to its assigned
    loss. Its first step runs against the original implication graph. -/
theorem closestSolo.detour (m : CriticalNet R S)
    (p : closestSolo R z t x y x y) (a : z x ≠ t x)
    (c : soloPaint R l x y) (b : z x ≠ l x) :
    ∃ f : gains z t l → S, Injective f ∧
      ∀ i, f i ∈ gains z l t ∧ connect (forceArc R t l) i.val (f i) ∧
        ¬forceArc R t l i.val (f i) ∧
        ∃ j w, connect (forceArc R t l) i.val j ∧ j ∈ gains z t l ∧
          forceArc R z t w j ∧ w ∈ edits z t ∧ w ∈ edits z l := by
  obtain ⟨f,g,h⟩ := p.reserve_other m a c b
  refine ⟨f,g,?_⟩
  intro i
  obtain ⟨u,v⟩ := h i
  obtain ⟨j,w,r,k,s,d,e⟩ := gains.departure m p a c b i.property
  exact ⟨u,v,gains.no_jump p a i.property u,j,w,r,k,
    ⟨m.simple.back _ _ s.1,s.2.symm.trans (gains.mem.mp k).2.symm⟩,d,e⟩

end Frontier

end Xinghan.Plane
