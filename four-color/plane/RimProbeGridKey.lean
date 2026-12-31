import RimProbeGridOrder

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}
variable {I J H : Finset Hue} {r s : Hue}
variable {F : Finset S} {j₀ : S × S}

def borderSpot (R : V → V → Prop) (z t : S → Hue) (i : S) : Prop :=
  z i ≠ t i ∧ ∃ j k : S, R j k ∧ R k i ∧ R j i ∧ z j = t j ∧ z k = t k

theorem closestSolo.first_spot (p : closestSolo R z t x y x y) (m : fanFrame R S)
    (a : z x ≠ t x) : ∃ i, borderSpot R z t i := by
  by_contra k
  have r : fillsTriangles R (fun i => z i = t i) := by
    intro i j w u v d b e
    by_contra n
    exact k ⟨w,n,i,j,u,v,d,b,e⟩
  obtain ⟨i,j,d,b,c⟩ := p.fixed_edge m a
  exact a (r.all m d b c x)

lemma soloPaint.near_fixed (p : closestSolo R z t x y x y) (a : z x ≠ t x)
    (b : soloPaint R l x y) (g : respectsFixed z t l)
    (h : z j = t j) (e : R j i) : z j ≠ l i := by
  intro w
  have d := (g j h).symm.trans w
  rcases b.all _ _ e d with ⟨u,_⟩|⟨u,_⟩
  · exact a (u ▸ h)
  rw [u,←p.fst.equal,←p.snd.equal] at h
  exact a h

theorem borderSpot.two (p : closestSolo R z t x y x y) (a : z x ≠ t x)
    (b : soloPaint R l x y) (g : respectsFixed z t l) (h : borderSpot R z t i) :
    l i = z i ∨ l i = t i := by
  obtain ⟨u,j,k,d,c,e,r,s⟩ := h
  have jk := p.fst.fixed_ne a p.snd.equal.symm r d
  have b₁ := p.fst.fixed_ne a p.snd.equal.symm r e
  have b₂ := p.fst.fixed_ne a p.snd.equal.symm s c
  have c₁ := p.snd.fixed_ne a.symm p.fst.equal.symm r.symm e
  have c₂ := p.snd.fixed_ne a.symm p.fst.equal.symm s.symm c
  rw [←r] at c₁
  rw [←s] at c₂
  rcases hue_in_four jk b₁ c₁ b₂ c₂ u (l i) with q|q|q|q
  · exact False.elim (soloPaint.near_fixed p a b g r e q.symm)
  · exact False.elim (soloPaint.near_fixed p a b g s c q.symm)
  · exact .inl q
  exact .inr q

end Frontier

end Xinghan.Plane
