import RimProbeCoastOne

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}

variable [Fintype V]

theorem landing.eight (z : MaximalNet R S)
    (s : U ⊆ S) (w : (S \ (U ∪ landing R S U)).Nonempty) (l : 2 ≤ U.card)
    (o : 6 ≤ (landing R S U).card) :
    8 ≤ leavingEdges R S U := by
  by_contra! u
  have t := sharedLand.cost R S U
  have k : (sharedLand R S U).card < (landing R S U).card := by omega
  obtain ⟨b,r,n⟩ := Finset.exists_mem_notMem_of_card_lt_card k
  obtain ⟨_,_,a,m,h⟩ := landing.mem.mp r
  have d (i) (e : i ∈ U) (v : R a i) : False := by
    have j := sharedLand.twice z m r n (z.simple.back _ _ h) e v
    omega
  have h := landing.isolate z s w l m d
  omega

theorem landing.large (z : MaximalNet R S)
    (s : U ⊆ S) (l : 2 ≤ U.card)
    (w : 2 ≤ (S \ (U ∪ landing R S U)).card) :
    8 ≤ leavingEdges R S U := by
  have u := Finset.card_pos.mp (show 0 < U.card by omega)
  have h := Finset.card_pos.mp (show 0 < (S \ (U ∪ landing R S U)).card by omega)
  apply landing.eight z s h l
  by_contra! k
  rcases z.internal_six (fun _ a => (landing.mem.mp a).1)
    (by omega) (landing.first s) u h (landing.guards z.toCriticalNet U) with y|y <;> omega
end Frontier

end Xinghan.Plane
