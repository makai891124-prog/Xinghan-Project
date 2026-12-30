import RimProbeWalk

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {P : Fin n → Fin n → Prop}
variable {m : V → V}

variable [Fintype V]

/-- Paths in an arbitrary symmetric subgraph missing the apex. -/
theorem apex_order (hr : Neighbours R) (p : Drawn R) (z : ApexRim R x u)
    (sub : ∀ i j, L i j → R i j) (sym : ∀ ⦃i j⦄, L i j → L j i)
    (k : ∀ i j, L i j → j ≠ x) :
    DiskOrder (fun i j => connect L (u i) (u j)) := by
  obtain ⟨m,o,t⟩ := all_roots p (rimTouch u) (L:=L) (fun i j e => sub j i (sym e))
  have w := apex_image hr z o k
  have g := quotient_undirected hr m
  have f := symmetric_parts sym
  have h : DiskOrder (connect (rimChord R L m u)) := by
    apply interlace_order
    · exact fun _ _ r => ⟨g.back _ _ r.1,f.symm r.2⟩
    intro a b c d e r s v y
    exact no_chords g o.drawn w e r s v.1 y.1
  refine ⟨⟨fun _ => f.refl _,fun e => f.symm e,fun e r => f.trans e r⟩,?_⟩
  intro a b c d e r s v y
  exact chord_path (h.flat e r s (path_chord z.inj sub f o t v)
    (path_chord z.inj sub f o t y))

/-- No disk separation is taken as an axiom. A cone on the far side supplies it. -/
theorem apex_disk (hr : Neighbours R) (p : Drawn R) (z : ApexRim R x u)
    (sub : ∀ i j, L i j → R i j)
    (k : ∀ i j, L i j → i ≠ x ∧ j ≠ x) : diskOrderOn (allEdges L) u := by
  intro H t
  have v (i j : V) (e : viaEdges H i j) : Kempe.Adj L i j :=
    via_all.mp (e.imp (fun q => t q) (fun q => t q))
  apply apex_order (L:=viaEdges H) hr p z
  · exact fun i j e => (v i j e).elim (sub i j) (fun r => hr.back _ _ (sub j i r))
  · exact fun _ _ e => e.symm
  · exact fun i j e => (v i j e).elim (fun r => (k i j r).2) (fun r => (k j i r).1)

end Frontier

end Xinghan.Plane
