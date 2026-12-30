import RimProbeCutPath

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

def outOf (R : V → V → Prop) (K : Finset V) := insideEdge R (fun i => i ∉ K)

structure JoinedCore (R : V → V → Prop) (x : V) (K : Finset V) : Prop where
  root : x ∈ K
  path : ∀ i ∈ K, connect (insideEdge R (fun v => v ∈ K)) x i

def seesCore (R : V → V → Prop) (K : Finset V) (v : V) := ∃ i ∈ K, R i v

lemma JoinedCore.expand (p : JoinedCore R x K)
    (q : ∀ i ∈ B, seesCore R K i) : JoinedCore R x (K ∪ B) := by
  have path (i : V) (e : i ∈ K) :
      connect (insideEdge R (fun v => v ∈ K ∪ B)) x i :=
    along_more (fun _ _ _ _ t => t) (fun _ t => Finset.mem_union_left _ t) (p.path _ e)
  refine ⟨Finset.mem_union_left _ p.root,?_⟩
  intro j r
  rcases Finset.mem_union.mp r with h|h
  · exact path j h
  obtain ⟨i,d,e⟩ := q j h
  exact connect_trans (path i d) (connect_of_rel ⟨e,Finset.mem_union_left _ d,r⟩)

lemma JoinedCore.gathered (p : JoinedCore R x K) (v : V) :
    connect (levelPath R (gather x K)) (gather x K v) v := by
  by_cases t : v ∈ K
  · rw [here_gather _ _ t]
    exact connect_mono (fun i j e => ⟨e.1,(here_gather x K e.2.1).trans
      (here_gather x K e.2.2).symm⟩) (p.path v t)
  rw [away_gather _ _ t]

lemma outside_gather (hr : Neighbours R) (e : outOf R K v w) :
    quotientAdj R (gather x K) v w :=
  fixed_edge hr (away_gather _ _ e.2.1) (away_gather _ _ e.2.2) e.1

variable [Fintype V]

theorem JoinedCore.drawing (p : JoinedCore R x K) (hr : Neighbours R) (h : Drawn R) :
    Drawn (quotientAdj R (gather x K)) := by
  apply draw_fibres hr h p.gathered
  intro i
  by_cases t : i ∈ K
  · rw [here_gather _ _ t,here_gather _ _ p.root]
  · exact congrArg _ (away_gather x K t)

end Frontier

end Xinghan.Plane
