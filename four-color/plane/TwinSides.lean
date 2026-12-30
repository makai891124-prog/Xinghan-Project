import DoubleJoin

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

variable {c d e h l : V} {f : V → Hue}

structure TwinSides (R : V → V → Prop) (x i a b c d e h l : V) : Prop
    extends TwoJoins R x i a b e h where
  xc : R x c
  xd : R x d
  ci : c ≠ i
  di : d ≠ i
  bc : R b c
  cd : R c d
  da : R d a
  il : R i l
  rest : residual x a b l
  el : e ≠ l
  hl : h ≠ l
  west : ∀ j, R x j → j = i ∨ j = a ∨ j = b ∨ j = c ∨ j = d
  east : ∀ j, R i j → j = x ∨ j = a ∨ j = b ∨ j = e ∨ j = h ∨ j = l

variable {u : Hue}

lemma exterior_triangle (r : Neighbours R) (k : TwinSides R x i a b c d e h l)
    (p : exteriorRow R x i a b e h f) :
    f a ≠ f c ∧ f a ≠ f d ∧ f c ≠ f d := by
  have off (j : V) (hj : R x j) := (r.diff _ _ hj).symm
  have v := p.1 b c ⟨(r.diff _ _ k.ib).symm,k.ci,off _ k.xb,off _ k.xc,k.bc⟩
  exact ⟨fun t => v (p.2.1.symm.trans t),
    (p.1 d a ⟨k.di,(r.diff _ _ k.ia).symm,off _ k.xd,off _ k.xa,k.da⟩).symm,
    p.1 c d ⟨k.ci,k.di,off _ k.xc,off _ k.xd,k.cd⟩⟩

theorem replace_first (r : Neighbours R) (s : CoversNames R S)
    (k : TwinSides R x i a b c d e h l) (p : exteriorRow R x i a b e h f)
    (u₀ : u = f c ∨ u = f d) (u₁ : u ≠ f e) (u₂ : u ≠ f l) :
    ProperOn (omitAt R x) (resetAt f i u) := by
  have r' : Neighbours (omitAt R x) := ⟨fun _ _ t =>
    ⟨t.2.1,t.1,r.back _ _ t.2.2⟩,fun _ _ t => r.diff _ _ t.2.2⟩
  have s' : CoversNames (omitAt R x) S := fun _ _ t => s _ _ t.2.2
  obtain ⟨ac,ad,_⟩ := exterior_triangle r k p
  have t : u ≠ f a := u₀.elim (fun q m => ac (m.symm.trans q))
    (fun q m => ad (m.symm.trans q))
  let _ : DecidableEq Hue := fun i j => Classical.propDecidable (i = j)
  apply restore_vertex r' s' p.1
  intro m
  obtain ⟨j,w,q⟩ := Finset.mem_image.mp m
  have v := (friend_mem.mp w).2
  rcases k.east _ v.2.2 with rfl|rfl|rfl|rfl|rfl|rfl
  · exact v.2.1 rfl
  · exact t q.symm
  · exact t (q.symm.trans p.2.1.symm)
  · exact u₁ q.symm
  · exact u₁ (q.symm.trans p.2.2.symm)
  · exact u₂ q.symm

end Xinghan.Plane
