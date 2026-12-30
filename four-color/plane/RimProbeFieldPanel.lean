import RimProbeFieldEdge

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K]
variable {i j k : Hue} {f g : V → Hue} {r : K} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {W : V → Hue → K} {p : (V → Hue) → K}


variable [Fintype V]

def weightedPanel (E : Finset (V × V)) (A : Finset (V → Hue))
    (W : V → Hue → K) (z : Hue → K) :=
  ∑ f ∈ A, siteWeight W f * edgeReading E z f

lemma SwapFamily.panel (h : SwapFamily E A) (W : V → Hue → K) (z : Hue → K) (i j : Hue) :
    weightedPanel E A W z = probeSum E (pairCloud K i j A) W z := by
  have b : A = Finset.univ.filter (fun f => f ∈ A) := by ext; simp
  unfold weightedPanel probeSum
  conv_lhs => rw [b,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  by_cases u : f ∈ A
  · have s : ∃ g ∈ A, sameOutside i j g f := ⟨f,u,fun _ => rfl⟩
    simp [u,pairCloud,s]
  by_cases v : edgeLegal E f
  · have t : ¬∃ g ∈ A, sameOutside i j g f := by
      rintro ⟨g,w,o⟩
      exact u (h.refill _ w _ v i j o)
    simp [u,pairCloud,t]
  simp [u,edgeReading.illegal v]

theorem SwapFamily.divisible (h : SwapFamily E A) (e : i ≠ j) (d : r ∣ z i - z j)
    (m : ∀ v, splitsAt r i j (W v)) :
    r ^ Fintype.card V ∣ weightedPanel E A W z := by
  rw [h.panel W z i j]
  exact probeSum.divisible (pairCloud.flat K i j A) e d m E
end Frontier

end Xinghan.Plane
