import RimProbeFieldSplit

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {m : V → ℕ}

variable [Fintype V] {p : Fin 5 → V} {Q : (V → Hue) → K}
variable {T : Finset Hue} {v u : V} {M : ℕ}


omit [Fintype V] in
lemma tonePart.total (A : Finset (V → Hue)) (v : V) :
    ∑ i ∈ siteTones A v, (tonePart A v i).card = A.card := by
  have t (i) : (tonePart A v i).card = ∑ f ∈ A, if f v = i then 1 else 0 := by
    simp [tonePart,Finset.sum_boole]
  simp only [t]
  rw [Finset.sum_comm]
  have u (f : V → Hue) (w : f ∈ A) :
      (∑ i ∈ siteTones A v, if f v = i then 1 else (0 : ℕ)) = 1 := by
    have r : f v ∈ siteTones A v := Finset.mem_image.mpr ⟨f,w,rfl⟩
    simp [r]
  rw [Finset.sum_congr rfl u]
  simp

omit [Fintype V] in
lemma siteTones.pick (h : 1 < A.card) :
    ∃ v i, i ∈ siteTones A v ∧ 2 ≤ (siteTones A v).card ∧
      (siteTones A v).card ≤ 4 ∧
      (siteTones A v).card * (tonePart A v i).card ≤ A.card ∧
      (tonePart A v i).card < A.card := by
  obtain ⟨f,u,g,l,e⟩ := Finset.one_lt_card.mp h
  have k : ∃ w, f w ≠ g w := by
    by_contra! s
    exact e (funext s)
  obtain ⟨v,m⟩ := k
  have a : f v ∈ siteTones A v := Finset.mem_image.mpr ⟨f,u,rfl⟩
  have b : g v ∈ siteTones A v := Finset.mem_image.mpr ⟨g,l,rfl⟩
  have t : 2 ≤ (siteTones A v).card := Finset.one_lt_card.mpr ⟨_,a,_,b,m⟩
  obtain ⟨i,j,s⟩ := Finset.exists_min_image (siteTones A v)
    (fun i => (tonePart A v i).card) ⟨_,a⟩
  have o : (siteTones A v).card * (tonePart A v i).card ≤ A.card := by
    have r := Finset.sum_le_sum s
    rw [tonePart.total] at r
    simpa using r
  have w := Nat.mul_le_mul_right (tonePart A v i).card t
  exact ⟨v,i,j,t,(Finset.card_le_univ _).trans hueSize.le,o,by omega⟩
end Frontier

end Xinghan.Plane
