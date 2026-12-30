import RimProbeFiveBand

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

open Spin Canopy
variable {p : Fin 5 → V} {s r m : Fin 5} {Q : V → V → Prop}
variable {f g : V → Hue}

structure FiveCap (L Q : V → V → Prop) (S : Finset V) (x : V) (p : Fin 5 → V) : Prop where
  simple : Neighbours Q
  plan : Drawn Q
  names : CoversNames Q S
  rim : FiveBand L p
  spoke : ∀ i, Q x (p i)
  sub : ∀ i j, L i j → Q i j
  miss : ∀ i j, L i j → i ≠ x ∧ j ≠ x

variable [Fintype V]

lemma FiveCap.disk (h : FiveCap L Q S x p) (s : Fin 5) :
    diskOrderOn (allEdges L) (ringShift p s) := by
  have b : FiveBand Q p := ⟨h.rim.inj,fun i => h.sub _ _ (h.rim.around i)⟩
  exact apex_disk h.simple h.plan ((b.rotate s).apex (fun i => h.spoke (s+i))) h.sub h.miss

lemma FiveBand.cap (z : MaximalNet R S) (h : FiveBand R p)
    (side : U ⊆ S \ pentSet p) (hu : U.Nonempty) (hv : (S \ (U ∪ pentSet p)).Nonempty)
    (q : fence R U (pentSet p)) :
    ∃ x ∈ U, ∃ Q, FiveCap (outOf R U) Q S x p := by
  obtain ⟨x,W,v,b,d,t⟩ :=
    component_touches z.simple z.drawn z.names (h.tight z) side hu hv q
  have a := b v
  have off (i) : p i ∉ U := fun r => (Finset.mem_sdiff.mp (side r)).2 (in_pent p i)
  refine ⟨x,a,quotientAdj R (gather x W),quotient_undirected z.simple _,d,
    gather_keep _ (Finset.mem_sdiff.mp (side a)).1 z.names _,h.far side,?_,?_,?_⟩
  · intro i
    obtain ⟨j,k,y⟩ := t _ (in_pent p i)
    exact ⟨fun e => off i (e ▸ a),j,_,y,here_gather _ _ k,
      away_gather _ _ (mt (@b _) (off i))⟩
  · intro i j k
    exact fixed_edge z.simple (away_gather _ _ (mt (@b i) k.2.1))
      (away_gather _ _ (mt (@b j) k.2.2)) k.1
  exact fun _ _ k => ⟨fun e => k.2.1 (e.symm ▸ a),fun e => k.2.2 (e.symm ▸ a)⟩

end Frontier

end Xinghan.Plane
