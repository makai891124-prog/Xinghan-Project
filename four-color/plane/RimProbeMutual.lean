import RimProbeEveryRim

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}
variable {a₁ b₁ c₁ t : V}

def bothNear (R : V → V → Prop) (x y v : V) := R x v ∧ R y v

lemma mutual_mem (z : CriticalNet R S) :
    v ∈ friends R (friends R S x) y ↔ bothNear R x y v := by
  rw [friend_mem,friend_mem]
  exact ⟨fun m => ⟨m.1.2,m.2⟩,fun m => ⟨⟨(z.names _ _ m.1).2,m.1⟩,m.2⟩⟩

lemma MaximalNet.other (z : MaximalNet R S) (e : R x y) (v : V) :
    ∃ i, bothNear R x y i ∧ i ≠ v := by
  obtain ⟨a,h,b,t,q⟩ := Finset.one_lt_card.mp
    (show 1 < (friends R (friends R S x) y).card by rw [z.common e];decide)
  by_cases r : a = v
  · subst v; exact ⟨_,(mutual_mem z.toCriticalNet).mp t,q.symm⟩
  exact ⟨_,(mutual_mem z.toCriticalNet).mp h,r⟩

lemma resolve_mutual {y₀ : V} (z : CriticalNet R S) (e : R x y)
    (a : bothNear R x y v) (b : bothNear R x y w) (d : v ≠ w) (t : bothNear R x y y₀) :
    y₀ = v ∨ y₀ = w := by
  by_contra n
  obtain ⟨r,s⟩ := not_or.mp n
  have q := Finset.two_lt_card.mpr
    ⟨y₀,(mutual_mem z).mpr t,v,(mutual_mem z).mpr a,w,(mutual_mem z).mpr b,r,s,d⟩
  exact not_lt.mpr (contact_bound z e) q

lemma no_mutual_edge (z : CriticalNet R S) (e : R x y)
    (a : bothNear R x y v) (b : bothNear R x y w) : ¬R v w := by
  intro t
  have full : CompleteWithin R {y,v,w} := by
    apply full_add z.simple
    · apply full_add z.simple
      · intro i hi j hj ne
        exact ne ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm) |>.elim
      · simpa only [Finset.mem_singleton,forall_eq] using t
    · simpa only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] using And.intro a.2 b.2
  have sub : ({y,v,w} : Finset V) ⊆ friends R S x := by
    intro i k
    simp only [Finset.mem_insert,Finset.mem_singleton] at k
    have h : R x i := by rcases k with rfl|rfl|rfl;exact e;exact a.1;exact b.1
    exact friend_mem.mpr ⟨(z.names _ _ h).2,h⟩
  exact no_fan_triangle z (z.names _ _ e).1 sub
    (Finset.card_eq_three.mpr ⟨y,v,w,z.simple.diff _ _ a.2,z.simple.diff _ _ b.2,
      z.simple.diff _ _ t,rfl⟩) full

end Frontier

end Xinghan.Plane
