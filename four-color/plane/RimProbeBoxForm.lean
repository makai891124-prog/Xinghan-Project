import RimProbeFieldFive

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

lemma huePower.char [IsDomain K] (b : Hue ≃ K) : CharP K 2 := by
  refine ⟨?_⟩
  intro n
  have d := not_iff_not.mpr (huePower.odd b n)
  rw [not_not] at d
  exact d.trans (by omega)

structure Box2 (K : Type) where
  nw : K
  ne : K
  sw : K
  se : K

def Box2.times (M N : Box2 K) : Box2 K :=
  ⟨M.nw*N.nw + M.ne*N.sw, M.nw*N.ne + M.ne*N.se,
   M.sw*N.nw + M.se*N.sw, M.sw*N.ne + M.se*N.se⟩

def Box2.trace (M : Box2 K) : K := M.nw + M.se

def Box2.total {I : Type} [Fintype I] (A : I → Box2 K) : Box2 K :=
  ⟨∑ i, (A i).nw, ∑ i, (A i).ne, ∑ i, (A i).sw, ∑ i, (A i).se⟩

def Box2.loop (M N O P Q : Box2 K) :=
  ((((M.times N).times O).times P).times Q).trace

def barBox (r s h : K) : Box2 K :=
  ⟨h*s,h,h*r*s,h*r⟩

lemma barBox.times (r s h t u k : K) :
    (barBox r s h).times (barBox t u k) = barBox r u (h*k*(s+t)) := by
  unfold barBox Box2.times
  simp only [Box2.mk.injEq]
  constructor
  · ring
  exact ⟨by ring,by ring,by ring⟩

lemma barBox.trace (r s h : K) :
    (barBox r s h).trace = h * (s+r) := by
  unfold Box2.trace barBox
  ring

lemma barBox.loop (r s t u v w x y l m h i j k a : K) :
    Box2.loop (barBox r s h) (barBox t u i) (barBox v w j) (barBox x y k)
      (barBox l m a) = h*i*(s+t)*j*(u+v)*k*(w+x)*a*(y+l)*(m+r) := by
  simp only [Box2.loop,barBox.times,barBox.trace]
end Frontier

end Xinghan.Plane
