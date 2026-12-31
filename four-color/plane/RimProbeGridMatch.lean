import RimProbeGridMeetAll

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

/-- The common entries are kept as boundary data. -/
def respectsFixed (z t l : S → Hue) : Prop :=
  ∀ i, z i = t i → z i = l i

lemma respectsFixed.swap (h : respectsFixed z t l) : respectsFixed t z l :=
  fun i a => a.trans (h i a.symm)

theorem closestSolo.rigid (p : closestSolo R z t x y x y)
    (a : z x ≠ t x) (c : soloPaint R l x y)
    (q : respectsFixed z t l) (g : z x ≠ l x) :
    edits z l = edits z t := by
  apply Finset.eq_of_subset_of_card_le _ (p.other a c g)
  intro i h
  rw [edits.mem] at h ⊢
  exact fun r => h (q i r)

theorem closestSolo.decode (p : closestSolo R z t x y x y)
    (a : z x ≠ t x) (c : soloPaint R l x y)
    (q : respectsFixed z t l) (g : z x ≠ l x)
    (k : z i ≠ t i) : z i ≠ l i := by
  rw [←edits.mem,p.rigid a c q g,edits.mem]
  exact k

end Frontier

end Xinghan.Plane
