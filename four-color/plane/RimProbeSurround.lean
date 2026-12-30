import RimProbeInside

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

structure Surrounds (R : V → V → Prop) (K : Finset V) (u : Fin n → V) : Prop where
  one : Injective u
  far : ∀ i, u i ∉ K
  spoke : ∀ i, seesCore R K (u i)
  step : ∀ {i j : Fin n}, i.val + 1 = j.val → R (u i) (u j)
  close : ∀ {i j : Fin n}, i.val + 1 = n → j.val = 0 → R (u i) (u j)

lemma Surrounds.apex (z : Surrounds R K u) (hr : Neighbours R) (p : JoinedCore R x K) :
    ApexRim (quotientAdj R (gather x K)) x u := by
  refine ⟨z.one,?_,?_,?_⟩
  · intro i
    obtain ⟨v,e,h⟩ := z.spoke i
    exact ⟨fun k => z.far i (k ▸ p.root),v,u i,h,here_gather _ _ e,away_gather _ _ (z.far i)⟩
  · intro i j e
    exact outside_gather hr ⟨z.step e,z.far i,z.far j⟩
  · intro i j e d
    exact outside_gather hr ⟨z.close e d,z.far i,z.far j⟩

variable [Fintype V]

theorem Surrounds.arc (z : Surrounds R K u) (hr : Neighbours R)
    (h : Drawn R) (p : JoinedCore R x K) : RimArc (outOf R K) u := by
  apply apex_arc (quotient_undirected hr _) (p.drawing hr h) (z.apex hr p)
  · exact fun _ _ e => outside_gather hr e
  · exact fun _ _ e => ⟨fun t => e.2.1 (t.symm ▸ p.root),fun t => e.2.2 (t.symm ▸ p.root)⟩
  · exact fun {i j} e => ⟨z.step e,z.far i,z.far j⟩

theorem Surrounds.hexagon {w : Fin 6 → V} (z : Surrounds R K w)
    (hr : Neighbours R) (h : Drawn R) (p : JoinedCore R x K) :
    Hex (outOf R K) w :=
  ⟨z.arc hr h p,.inl ⟨z.close rfl rfl,z.far 5,z.far 0⟩⟩

end Frontier

end Xinghan.Plane
