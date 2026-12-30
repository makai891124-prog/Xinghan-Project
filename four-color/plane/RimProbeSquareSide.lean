import RimProbeBelt

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {R L : V → V → Prop} {a b c d x i j : V} {U S K W : Finset V}
variable {H J : Prop → Prop → Prop}
variable {u : Fin 4 → V} {f g : V → Hue}
variable {Q : V → V → Prop}

lemma SquareBand.step (h : SquareBand L u) {r s : Fin 4} (d : r.val+1=s.val) : L (u r) (u s) := by
  match r with
  | 0 =>
    rw [show s = 1 by omega]
    exact h.first
  | 1 =>
    rw [show s = 2 by omega]
    exact h.second
  | 2 =>
    rw [show s = 3 by omega]
    exact h.third
  | 3 => omega

lemma SquareBand.far (h : SquareBand R u) (side : U ⊆ S \ fourSet u) :
    SquareBand (outOf R U) u := by
  have s (i : Fin 4) : u i ∉ U := fun w => (Finset.mem_sdiff.mp (side w)).2 (four_in_set u i)
  exact ⟨⟨h.first,s 0,s 1⟩,⟨h.second,s 1,s 2⟩,⟨h.third,s 2,s 3⟩,⟨h.close,s 3,s 0⟩⟩

theorem SquareBand.cap (z : CriticalNet R S) (h : SquareBand R u) (g : Injective u)
    (side : U ⊆ S \ fourSet u) (hu : U.Nonempty) (hv : (S \ (U ∪ fourSet u)).Nonempty)
    (q : fence R U (fourSet u)) :
    ∃ x Q, Cap (outOf R U) Q S x u := by
  obtain ⟨x,W,v,b,d,t⟩ :=
    component_touches z.simple z.drawn z.names (h.tight z) side hu hv q
  have a := b v
  have off (i : Fin 4) : u i ∉ U := fun r =>
    (Finset.mem_sdiff.mp (side r)).2 (four_in_set u i)
  let Q := quotientAdj R (gather x W)
  have sub (i j) (k : outOf R U i j) : Q i j :=
    fixed_edge z.simple (away_gather _ _ (mt (@b i) k.2.1))
      (away_gather _ _ (mt (@b j) k.2.2)) k.1
  refine ⟨x,Q,quotient_undirected z.simple _,d,
    gather_keep _ (Finset.mem_sdiff.mp (side a)).1 z.names _,?_,sub,?_⟩
  · refine ⟨g,?_,?_,?_⟩
    · intro i
      obtain ⟨j,k,y⟩ := t _ (four_in_set u i)
      exact ⟨fun e => off i (e ▸ a),j,_,y,here_gather _ _ k,
        away_gather _ _ (mt (@b _) (off i))⟩
    · exact fun {i j} k => sub _ _ ((h.far side).step k)
    intro i j k l
    rw [show i = 3 by omega,show j = 0 by omega]
    exact sub _ _ (h.far side).close
  exact fun _ _ k => ⟨fun e => k.2.1 (e.symm ▸ a),fun e => k.2.2 (e.symm ▸ a)⟩

end Frontier

end Xinghan.Plane
