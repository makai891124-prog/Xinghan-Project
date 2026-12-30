import FixedNinth

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Kempe (Link Two Adj Noncrossing switchAt)
variable {a b c d j : V} {m n u v w : Hue} {F : Tables V} {f : V → Hue}

def atEnds (R : V → V → Prop) (a c d b : V) (F : Tables V) :=
  (∀ f ∈ F, Kempe.Proper R f) ∧
  ∀ f ∈ F, ∀ j, j = a ∨ j = b → ∀ u v, switchAt R f u v j c = f c →
    switchAt R f u v j d = f d → switchAt R f u v j ∈ F

def middleSlice (F : Tables V) (c d : V) (z : Hue × Hue) :=
  F.filter fun f => (f c,f d) = z

lemma slice_ends (h : atEnds R a c d b F) (z : Hue × Hue) :
    EndFamily R a c d b z.1 z.2 (middleSlice F c d z) := by
  rcases z with ⟨m,n⟩
  have mid (f : V → Hue) (t : f ∈ middleSlice F c d (m,n)) :
      f ∈ F ∧ f c = m ∧ f d = n :=
    ⟨(Finset.mem_filter.mp t).1,Prod.mk.inj (Finset.mem_filter.mp t).2⟩
  refine ⟨fun _ t => h.1 _ (mid _ t).1,fun _ t => (mid _ t).2.1,fun _ t => (mid _ t).2.2,?_⟩
  intro f t j e u v l r
  obtain ⟨m,p,q⟩ := mid f t
  exact Finset.mem_filter.mpr ⟨h.2 _ m _ e _ _ (l.trans p.symm) (r.trans q.symm),Prod.ext l r⟩

lemma all_slices (F : Tables V) (c d : V) :
    F.card = ∑ z : Hue × Hue, (middleSlice F c d z).card :=
  Finset.card_eq_sum_card_fiberwise (f:=fun f : V → Hue => (f c,f d))
    (fun _ _ => Finset.mem_univ _)

theorem one_ninth (r : ArcFour R a c d b) (k : atEnds R a c d b F) :
    F.card ≤ 9 * (reachBins R F a b).card := by
  rw [all_slices F c d,all_slices (reachBins R F a b) c d,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  have e : middleSlice (reachBins R F a b) c d z =
      reachBins R (middleSlice F c d z) a b := Finset.filter_comm _ _ _
  rw [e]
  exact fixed_ninth r (slice_ends k z)

inductive EndReach (R : V → V → Prop) (a c d b : V) (f : V → Hue) : (V → Hue) → Prop
  | start : EndReach R a c d b f f
  | more {g : V → Hue} {j : V} {u v : Hue} (p : EndReach R a c d b f g) (atEnd : j = a ∨ j = b)
      (keepC : switchAt R g u v j c = g c) (keepD : switchAt R g u v j d = g d) :
      EndReach R a c d b f (switchAt R g u v j)

theorem end_connection [Fintype V] (r : ArcFour R a c d b) (p : Kempe.Proper R f) :
    ∃ g, EndReach R a c d b f g ∧ Kempe.Proper R g ∧ g c = f c ∧ g d = f d ∧ hasPair R a b g := by
  let F := Finset.univ.filter (EndReach R a c d b f)
  have valid (g : V → Hue) (h : g ∈ F) : Kempe.Proper R g ∧ g c = f c ∧ g d = f d := by
    have t := (Finset.mem_filter.mp h).2
    clear h
    induction t with
    | start => exact ⟨p,rfl,rfl⟩
    | more _ _ l q ih =>
      exact ⟨Kempe.switchAt_proper ih.1 _ _ _,l.trans ih.2.1,q.trans ih.2.2⟩
  have h : EndFamily R a c d b (f c) (f d) F := by
    refine ⟨fun _ t => (valid _ t).1,fun _ t => (valid _ t).2.1,fun _ t => (valid _ t).2.2,?_⟩
    intro g t j e u v l q
    obtain ⟨_,y,z⟩ := valid g t
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,.more (Finset.mem_filter.mp t).2 e
      (l.trans y.symm) (q.trans z.symm)⟩
  obtain ⟨g,t,w⟩ := fixed_route r h ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.start⟩⟩
  exact ⟨g,(Finset.mem_filter.mp t).2,h.valid _ t,h.fixC _ t,h.fixD _ t,w⟩

end Xinghan.Plane
