import SideTestGoal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

variable {c d e h l : V} {f : V → Hue}

lemma palette_bound {u v w t : Hue} (uv : u ≠ v) (uw : u ≠ w) (ut : u ≠ t)
    (vw : v ≠ w) (vt : v ≠ t) (wt : w ≠ t) (s : Hue) :
    s = u ∨ s = v ∨ s = w ∨ s = t := by
  have p : ({u,v,w,t} : Finset Hue) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    have h : Fintype.card Hue = 4 := by decide
    simp [h,uv,uw,ut,vw,vt,wt]
  simpa only [Finset.mem_insert,Finset.mem_singleton] using
    (show s ∈ ({u,v,w,t} : Finset Hue) from p.symm ▸ Finset.mem_univ _)

def fitsSides (R : V → V → Prop) (a b e h : V) (f : V → Hue) :=
  ProperOn R f ∧ f a = f b ∧ f e = f h

lemma fit_exterior (x i : V) (p : fitsSides R a b e h f) :
    exteriorRow R x i a b e h f :=
  ⟨fun j k q => p.1 j k q.2.2.2.2,p.2⟩

theorem centre_options (r : Neighbours R) (k : TwinSides R x i a b c d e h l)
    (p : fitsSides R a b e h f) :
    (f i = f c ∨ f i = f d) ∧ f i ≠ f e ∧ f i ≠ f l := by
  obtain ⟨ac,ad,cd⟩ := exterior_triangle r k (fit_exterior x i p)
  refine ⟨?_,p.1 _ _ k.ie,p.1 _ _ k.il⟩
  exact ((palette_bound (p.1 _ _ k.xa) (p.1 _ _ k.xc) (p.1 _ _ k.xd) ac ad cd (f i)).resolve_left
    (p.1 _ _ k.xi).symm).resolve_left (p.1 _ _ k.ia)

theorem fits_mismatch (r : Neighbours R) (k : TwinSides R x i a b c d e h l)
    (p : fitsSides R a b e h f) : ¬sameUnordered f c d e l := by
  obtain ⟨u,m,n⟩ := centre_options r k p
  rintro (⟨ce,dl⟩ | ⟨cl,de⟩)
  · exact u.elim (fun w => m (w.trans ce)) (fun w => n (w.trans dl))
  · exact u.elim (fun w => n (w.trans cl)) (fun w => m (w.trans de))

end Xinghan.Plane
