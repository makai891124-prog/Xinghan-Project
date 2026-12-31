import RimProbeGridAgree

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
variable {I J H : Finset Hue} {r s : Hue}

/-- The only edge in the two-colour component of x is xy. -/
structure isolatedPair (R : V → V → Prop) (z : S → Hue) (x y : S) : Prop where
  link : R x y
  legal : edgeLegal (arcPorts R S) z
  left : ∀ i : S, R x i → z y = z i → i = y
  right : ∀ i : S, R y i → z x = z i → i = x

lemma gridPick.left (m : Neighbours R) (k : soloPaint R t x y)
    (b : z x ∈ I) (h : R x i)
    (e : gridPick z t y I y = gridPick z t y I i) : i = y := by
  have n : x ≠ y := fun g => m.diff _ _ k.link (congrArg Subtype.val g)
  have a : gridPick z t y I i = .inr (t y) := e.symm.trans (by simp [gridPick])
  have j := (col a n b).1
  rcases k.all _ _ h (k.equal.trans j.symm) with ⟨_,d⟩|⟨d,_⟩
  · exact d
  exact False.elim (n d)

lemma gridPick.right (m : Neighbours R) (k : soloPaint R z x y)
    (b : z x ∈ I) (h : R y i)
    (e : gridPick z t y I x = gridPick z t y I i) : i = x := by
  have n : x ≠ y := fun g => m.diff _ _ k.link (congrArg Subtype.val g)
  have a : gridPick z t y I i = .inl (z x) := e.symm.trans (by simp [gridPick,n,b])
  have j := (row a).1
  rcases k.all _ _ h (k.equal.symm.trans j.symm) with ⟨d,_⟩|⟨_,d⟩
  · exact False.elim (n d.symm)
  exact d

end Frontier

end Xinghan.Plane
