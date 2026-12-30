import RimProbeFieldNormal
import Mathlib.Algebra.Polynomial.Degree.Lemmas

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Polynomial
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {a b c d : Polynomial K}


def apartOver (a b : Polynomial K) :=
  ∃ u : K, u ≠ 0 ∧ ∃ v w : Polynomial K, C u = v * a + w * b

def dividesOver (a d : Polynomial K) :=
  ∃ u : K, u ≠ 0 ∧ a ∣ C u * d

omit [IsDomain K] in
lemma apartOver.flip (h : apartOver a b) : apartOver b a := by
  obtain ⟨u,e,v,w,l⟩ := h
  exact ⟨u,e,w,v,l.trans (add_comm _ _)⟩

lemma apartOver.unitL (b : Polynomial K) : apartOver 1 b :=
  ⟨1,one_ne_zero,1,0,by simp⟩

lemma apartOver.pair (h : apartOver a c) (k : apartOver b c) : apartOver (a*b) c := by
  obtain ⟨u,e,v,w,l⟩ := h
  obtain ⟨y,f,m,n,r⟩ := k
  refine ⟨u*y,mul_ne_zero e f,v*m,v*a*n+w*m*b+w*n*c,?_⟩
  rw [map_mul,l,r]
  ring

lemma apartOver.powerL (h : apartOver a b) (n : ℕ) : apartOver (a^n) b := by
  induction n with
  | zero => simpa using unitL b
  | succ n ih => rw [pow_succ]; exact ih.pair h

lemma apartOver.power (h : apartOver a b) (n : ℕ) : apartOver (a^n) (b^n) :=
  ((h.powerL n).flip.powerL n).flip

lemma dividesOver.multiply (s : apartOver a b) (h : dividesOver a d) (k : dividesOver b d) :
    dividesOver (a*b) d := by
  obtain ⟨u,e,v,w,l⟩ := s
  obtain ⟨x,p,t,y⟩ := h
  obtain ⟨z,q,m,n⟩ := k
  refine ⟨u*(x*z),mul_ne_zero e (mul_ne_zero p q),v*(C x)*m+w*(C z)*t,?_⟩
  rw [map_mul,map_mul,l]
  calc
    _ = v*a*(C x)*(C z*d)+w*b*(C z)*(C x*d) := by ring
    _ = _ := by rw [n,y];ring
end Frontier

end Xinghan.Plane
