import RimProbeGridName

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
variable {F : Finset S} {j₀ : S × S}

variable {n m : ℕ} {g h : ℕ → S}

/-- The geometry of a single edge can block this particular
    row/column repair even in graphs that are properly colourable. -/
theorem isolatedPair.degree_parity (u : fanFrame R S) (k : twoCorners R x y)
    (d : isolatedPair R z x y) :
    (friends R S x.val).card % 2 = (friends R S y.val).card % 2 := by
  obtain ⟨_,a⟩ := u.star x
  obtain ⟨_,b⟩ := u.star y
  exact d.side_lengths u.simple u.names ((show 3 ≤ 5 by omega).trans (u.low x))
    ((show 3 ≤ 5 by omega).trans (u.low y)) a b k

theorem gridMatch.mixed_parity (u : fanFrame R S) (k : twoCorners R x y)
    (h : (friends R S x.val).card % 2 ≠ (friends R S y.val).card % 2)
    (q : soloPaint R z x y) (l : soloPaint R t x y) : ∃ σ, gridMatch z t x σ :=
  of_no_isolated u.simple q l (fun ⟨_,d⟩ => h (d.degree_parity u k))
end Frontier

end Xinghan.Plane
