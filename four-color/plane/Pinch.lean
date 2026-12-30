import Density

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S : Finset V} {x a b : V}

def omitAt (R : V → V → Prop) (x i j : V) : Prop :=
  i ≠ x ∧ j ≠ x ∧ R i j

lemma omit_smaller (hr : Neighbours R) (hg : Drawn R) (hs : CoversNames R S)
    (x : V) : Neighbours (omitAt R x) ∧ Drawn (omitAt R x) ∧
    CoversNames (omitAt R x) (S.erase x) := by
  refine ⟨⟨fun i j e => ⟨e.2.1,e.1,hr.back _ _ e.2.2⟩,
    fun _ _ e => hr.diff _ _ e.2.2⟩,fewer_edges hg (fun _ _ e => e.2.2),?_⟩
  rintro i j ⟨a,b,h⟩
  obtain ⟨hi,hj⟩ := hs _ _ h
  exact ⟨Finset.mem_erase.mpr ⟨a,hi⟩,Finset.mem_erase.mpr ⟨b,hj⟩⟩

def pinch (x a b : V) := fuse b a ∘ fuse x a

lemma pinch_eq (x a b i : V) :
    pinch x a b i = if i = x ∨ i = b then a else i := by
  by_cases e : i = x
  · rw [pinch,comp_apply,e,fuse_here,fuse_there,ite_eq_left (Or.inl rfl)]
  · simp only [pinch,comp_apply,fuse,ite_false,e,false_or]

lemma pinch_keeps {i j : V} (hr : Neighbours R) (nx : i ≠ x) (ny : j ≠ x)
    (gap : ¬R a b) (e : R i j) : pinch x a b i ≠ pinch x a b j := by
  rw [pinch_eq,pinch_eq]
  by_cases ib : i = b
  · subst i
    have d := hr.diff _ _ e
    rw [ite_eq_left (Or.inr rfl),ite_eq_right (not_or.mpr ⟨ny,d.symm⟩)]
    intro z
    exact gap (z.symm ▸ hr.back _ _ e)
  by_cases jb : j = b
  · subst j
    rw [ite_eq_left (Or.inr rfl),ite_eq_right (not_or.mpr ⟨nx,ib⟩)]
    intro z
    exact gap (z ▸ e)
  rw [ite_eq_right (not_or.mpr ⟨nx,ib⟩),ite_eq_right (not_or.mpr ⟨ny,jb⟩)]
  exact hr.diff _ _ e

lemma pinch_in (ha : a ∈ S) (xa : x ≠ a) (b : V) {i : V} (hi : i ∈ S) :
    pinch x a b i ∈ S.erase x := by
  rw [pinch_eq]
  split
  next => exact Finset.mem_erase.mpr ⟨xa.symm,ha⟩
  next t => exact Finset.mem_erase.mpr ⟨(not_or.mp t).1,hi⟩

lemma two_reductions (hr : Neighbours R) (hg : Drawn R) (hs : CoversNames R S)
    (ha : R x a) (hb : R x b) (ab : a ≠ b) :
    Neighbours (quotientAdj R (pinch x a b)) ∧ Drawn (quotientAdj R (pinch x a b)) ∧
    CoversNames (quotientAdj R (pinch x a b)) (S.erase x) := by
  have xa := hr.diff _ _ ha
  have xb := hr.diff _ _ hb
  have once := collapse_edge hg ha xa
  have e : quotientAdj R (fuse x a) b a :=
    ⟨ab.symm,b,x,hr.back _ _ hb,ite_eq_right xb.symm,fuse_here x a⟩
  have twice := collapse_edge once e ab.symm
  refine ⟨quotient_undirected hr _,fewer_edges twice ?_,?_⟩
  · rintro _ _ ⟨d,i,j,hi,rfl,rfl⟩
    refine ⟨d,fuse x a i,fuse x a j,⟨fun e => ?_,i,j,hi,rfl,rfl⟩,rfl,rfl⟩
    exact d (congrArg (fuse b a) e)
  · rintro _ _ ⟨_,i,j,hi,rfl,rfl⟩
    have aS := (hs _ _ ha).2
    exact ⟨pinch_in aS xa b (hs _ _ hi).1,pinch_in aS xa b (hs _ _ hi).2⟩

end Xinghan.Plane
