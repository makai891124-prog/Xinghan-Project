import RimProbeRestore

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {R L : V → V → Prop} {a b c d x i j : V} {U S K W : Finset V}
variable {H J : Prop → Prop → Prop}

/-- Each diagonal can differ at its ends. Some row has exactly one repeated pair. -/
structure BothWays (H : Prop → Prop → Prop) : Prop where
  firstNeg : H False False ∨ H False True
  lastNeg : H False False ∨ H True False
  apart : H True False ∨ H False True

lemma BothWays.mirror (h : BothWays H) : BothWays (fun a b => H b a) :=
  ⟨h.lastNeg,h.firstNeg,h.apart.symm⟩

lemma shared_corner (h : BothWays H) (g : BothWays J) (a : H True False) :
    ∃ p q, H p q ∧ J p q := by
  by_cases k : J True False
  · exact ⟨_,_,a,k⟩
  rcases h.firstNeg with v|v
  · exact ⟨_,_,v,g.lastNeg.resolve_right k⟩
  exact ⟨_,_,v,g.apart.resolve_left k⟩

theorem shared_pair (h : BothWays H) (g : BothWays J) : ∃ p q, H p q ∧ J p q := by
  rcases h.apart with v|v
  · exact shared_corner h g v
  obtain ⟨p,q,i,j⟩ := shared_corner h.mirror g.mirror v
  exact ⟨q,p,i,j⟩

def squareRows (L : V → V → Prop) (a b c d : V) (s t : Prop) :=
  ∃ f : V → Hue, Kempe.Proper L f ∧ (f a = f c ↔ s) ∧ (f b = f d ↔ t)

lemma two_possibilities {A : Prop → Prop} {p : Prop} (h : A p) :
    A True ∨ A False := by
  by_cases q : p
  · left
    rwa [show True = p from propext (iff_true_intro q).symm]
  right
  rwa [show False = p from propext (iff_false_intro q).symm]

end Frontier

end Xinghan.Plane
