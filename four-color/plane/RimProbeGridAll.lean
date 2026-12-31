import RimProbeGridMatch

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

lemma soloPaint.fixed_ne (d : soloPaint R z x y) (a : z x ≠ t x) (b : t y = t x)
    (p : z i = t i) (k : R i j) : z i ≠ z j := by
  intro r
  rcases d.all _ _ k r with ⟨e,_⟩|⟨e,_⟩
  · exact a (e ▸ p)
  rw [e,←d.equal,b] at p
  exact a p

def fillsTriangles (R : V → V → Prop) (P : S → Prop) :=
  ∀ i j k : S, R i j → R j k → R i k → P i → P j → P k

theorem closestSolo.third (p : closestSolo R z t x y x y)
    (a : z x ≠ t x) (c : soloPaint R l x y)
    (q : respectsFixed z t l) (b : z x ≠ l x) (d : t x ≠ l x) :
    fillsTriangles R (fun i => z i = t i) := by
  intro i j k ij jk ik u v
  have hr := p.fst.fixed_ne a p.snd.equal.symm u ij
  have e := p.fst.fixed_ne a p.snd.equal.symm u ik
  have f := p.fst.fixed_ne a p.snd.equal.symm v jk
  have g := p.snd.fixed_ne (Ne.symm a) p.fst.equal.symm u.symm ik
  have h := p.snd.fixed_ne (Ne.symm a) p.fst.equal.symm v.symm jk
  have r := c.fixed_ne (Ne.symm b) p.fst.equal.symm (q _ u).symm ik
  have s := c.fixed_ne (Ne.symm b) p.fst.equal.symm (q _ v).symm jk
  rw [←u] at g
  rw [←v] at h
  rw [←q _ u] at r
  rw [←q _ v] at s
  by_contra n
  have t₁ := p.decode a c q b n
  have t₂ := p.swap.decode a.symm c q.swap d (Ne.symm n)
  rcases hue_in_four hr e g f h n (l k) with o|o|o|o
  · exact r o.symm
  · exact s o.symm
  · exact t₁ o.symm
  exact t₂ o.symm

end Frontier

end Xinghan.Plane
