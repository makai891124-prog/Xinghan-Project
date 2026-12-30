import RimProbeFullFan

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

lemma MaximalNet.fan (z : MaximalNet R S) (t : x ∈ S)
    (e : (friends R S x).card = n) : ∃ u : Fin n → V, FullFan R x u := by
  obtain ⟨D,ft,G,k,h,m⟩ := cheapest z.drawn
  have s : 0 < (friends R S x).card :=
    lt_of_lt_of_le (by decide : 0 < 4) (at_least_four z.toCriticalNet t)
  obtain ⟨v,p⟩ := Finset.card_pos.mp s
  obtain ⟨i,d,_⟩ := h.edge _ _ (friend_mem.mp p).2
  obtain ⟨l,r⟩ := first_lap G.faceI i
  have a := drawing_fan z h m r
  rw [d] at a
  have b := (a.card z.toCriticalNet).symm.trans e
  rw [← b]
  exact ⟨_,a⟩

variable [Fintype V]

/-- For distinct nonadjacent vertices, any two distinct common neighbours are adjacent. -/
theorem MaximalNet.no_empty_square (z : MaximalNet R S)
    (d : x ≠ y) (off : ¬R x y)
    (a : R x v) (b : R x w) (e : R v y) (f : R w y) (ne : v ≠ w) : R v w := by
  obtain ⟨u,h⟩ := z.fan (z.names _ _ a).1 rfl
  obtain ⟨i,rfl⟩ := h.full _ a
  obtain ⟨j,rfl⟩ := h.full _ b
  exact h.toApexRim.shortcut z.toCriticalNet d.symm
    (fun i t => off (t ▸ h.spoke i)) e f (fun q => ne (congrArg u q))

theorem MaximalNet.square_diagonal (z : MaximalNet R S)
    {u : Fin 4 → V} (h : SquareBand R u) (f : Injective u) :
    R (u 0) (u 2) ∨ R (u 1) (u 3) := by
  by_cases e : R (u 0) (u 2)
  · exact .inl e
  exact .inr (z.no_empty_square (f.ne (by decide)) e
    h.first (z.simple.back _ _ h.close) h.second (z.simple.back _ _ h.third) (f.ne (by decide)))

end Frontier

end Xinghan.Plane
