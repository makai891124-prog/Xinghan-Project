import RimProbeBoxSingle

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I W K : Type} [CommRing K] [IsDomain K]
variable {s : I → I} {E : Finset (V × V)} {p : I → Fin 5 → V}
variable {D : Finset (W × W)} {b : Hue ≃ K}

lemma branchTip.inside {w : Fin 5 → V} {r t : Fin 5} {k : Fin 4} {i a : I}
    (l : setBranch i (branchTip w r k) = Sum.inr (a,some t)) : r+1 = t := by
  unfold branchTip at l
  split_ifs at l <;> simp [setBranch] at l
  exact l.2

lemma bandEdge.no_back {i a : I} {d h : BandPort} (p : I → Fin 5 → V) :
    bandEdge p i d ≠ (bandEdge p a h).swap := by
  intro n
  have x : h.1 + 1 = d.1 := branchTip.inside (w:=p a) (r:=h.1) (k:=h.2) (i:=a) (a:=i)
    (congrArg Prod.fst n).symm
  have y : d.1 + 1 = h.1 := branchTip.inside (w:=p i) (r:=d.1) (k:=d.2) (i:=i) (a:=a)
    (congrArg Prod.snd n)
  rw [←x] at y
  exact (by decide : ∀ r : Fin 5, r+1+1 ≠ r) _ y

theorem bandGraph.single [Fintype I] (y : singleWall E) (p : I → Fin 5 → V) :
    singleWall (bandGraph E p) := by
  intro d u t
  obtain ⟨h,rfl⟩ := bandGraph.edge_type u
  obtain ⟨j,n⟩ := bandGraph.edge_type t
  rcases h with ⟨⟨a,c⟩,m⟩|⟨i,r⟩ <;> rcases j with ⟨⟨l,w⟩,z⟩|⟨j,k⟩
  · simp [liftEdge] at n
    obtain ⟨rfl,rfl⟩ := n
    exact y _ m z
  · simp [liftEdge,bandEdge] at n
  · simp [liftEdge,bandEdge] at n
  exact bandEdge.no_back (i:=j) (a:=i) (d:=k) (h:=r) p n
end Frontier

end Xinghan.Plane
