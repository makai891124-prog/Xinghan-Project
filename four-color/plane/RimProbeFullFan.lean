import RimProbeDartRing

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R Q : V → V → Prop} {x i j : D}
variable {n : ℕ} {a b c : V} {u : Fin n → V} {S : Finset V}

structure FullFan (R : V → V → Prop) (a : V) (u : Fin n → V) : Prop
    extends ApexRim R a u where
  full : ∀ v, R a v → ∃ i, u i = v

lemma FullFan.card (z : CriticalNet R S) (h : FullFan R a u) :
    (friends R S a).card = n := by
  have v : friends R S a = Finset.univ.image u := by
    ext b
    rw [friend_mem,Finset.mem_image]
    constructor
    · intro p
      obtain ⟨j,r⟩ := h.full _ p.2
      exact ⟨_,Finset.mem_univ j,r⟩
    rintro ⟨i,_,rfl⟩
    exact ⟨(z.names _ _ (h.spoke i)).2,h.spoke i⟩
  rw [v,Finset.card_image_of_injective _ h.inj,Finset.card_univ,Fintype.card_fin]

def lapSites (G : Hypermap D) (k : D → V) (x : D) (n : ℕ) (i : Fin n) :=
  k (G.edge (G.face^[i.val] x))

variable [Fintype D]

lemma lap_labels (h : Drawing G k R) (x : D) (i : ℕ) : k (G.face^[i] x) = k x :=
  (h.region _ _).mpr (G.cfaceC.mp (fconnect_iterate _ _ _))

theorem drawing_fan (z : MaximalNet R S) (h : Drawing G k R) (m : Economical G R)
    (r : Lap G.face x n) : FullFan R (k x) (lapSites G k x n) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i j e
    have eq := no_parallel z.simple h m
      ((lap_labels h x i.val).trans (lap_labels h x j.val).symm) e
    rcases lt_trichotomy i.val j.val with t|t|t
    · exact (r.distinct G.faceI t j.isLt eq).elim
    · exact Fin.ext t
    exact (r.distinct G.faceI t i.isLt eq.symm).elim
  · intro i
    have v := all_live z.simple h m (G.face^[i.val] x)
    rw [lap_labels h] at v
    exact v
  · intro i j t
    unfold lapSites
    rw [← t,Function.iterate_succ_apply']
    exact z.consecutive h m _
  · intro i j t w
    have e := z.consecutive h m (G.face^[i.val] x)
    rw [←Function.iterate_succ_apply' G.face i.val x,show i.val.succ = n from t,r.closes] at e
    unfold lapSites
    rw [w,Function.iterate_zero_apply]
    exact e
  intro v e
  obtain ⟨j,s,t⟩ := h.edge _ _ e
  obtain ⟨i,q⟩ := r.full ((h.region _ _).mp s.symm)
  exact ⟨i,by rw [lapSites,q,t]⟩

end Frontier

end Xinghan.Plane
