import RimProbeExtraLink

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R L : V → V → Prop}
variable {x a b c v w : V} {S : Finset V}

/-- The two identifications are simultaneous. One pair flanks the
    erased spoke, the other pair can be any remaining separated pair. -/
theorem MaximalNet.two_pairs (z : MaximalNet R S) (e : R x a)
    (q : bothNear R x a v) (t : bothNear R x a w) (r : v ≠ w)
    (d : R x b) (g : R x c) (i : b ≠ a) (j : c ≠ a)
    (rv : Xinghan.Plane.residual x b c v) (rw : Xinghan.Plane.residual x b c w) (gap : ¬R b c) :
    ∃ f : V → Hue, Kempe.Proper (omitAt R x) f ∧ f v = f w ∧ f b = f c := by
  let Q := withEdge (unhook R x a) v w
  have per : Neighbours Q := withEdge_back (unhook_back z.simple _ _) r
  have cover : CoversNames Q S :=
    withEdge_names (fun i j h => z.names i j h.1) (z.names _ _ q.1).2 (z.names _ _ t.1).2
  have h := z.exchange e q t r
  have sub (s l) (k : omitAt R x s l) : Q s l :=
    .inl ⟨k.2.2,fun a => k.1 a.1,fun a => k.2.1 a.2⟩
  have u : x ≠ a := z.simple.diff _ _ e
  have l : Q x b := .inl ⟨d,fun a => i a.2,fun a => u a.1⟩
  have m : Q x c := .inl ⟨g,fun a => j a.2,fun a => u a.1⟩
  obtain ⟨simple,p,ns⟩ := joined_smaller per h cover l m
  have link : joinedGraph Q x b c v w :=
    residual_edge rv rw per (.inr (.inl ⟨rfl,rfl⟩))
  have n : ¬ joinedGraph R x b c v w :=
    fun o => no_mutual_edge z.toCriticalNet e q t (residual_only rv rw o)
  have y := joined_smaller z.simple z.drawn z.names d g
  obtain ⟨f,s,k⟩ := fuse_on_extra z.toCriticalNet (Finset.erase_ssubset (z.names _ _ e).1)
    simple p ns link y.1 (fold_contains sub b c) n
  obtain ⟨ok,eq⟩ := joined_supplies z.simple gap s
  refine ⟨f ∘ pinch x b c,fun _ _ a => ok _ _ a,?_,eq⟩
  rwa [comp_apply,comp_apply,residual_fixed rv,residual_fixed rw]

end Frontier

end Xinghan.Plane
