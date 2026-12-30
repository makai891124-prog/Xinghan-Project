import RimProbeFieldRaise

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


def siteTones (A : Finset (V → Hue)) (v : V) := A.image fun f => f v

def tonePart (A : Finset (V → Hue)) (v : V) (i : Hue) := A.filter fun f => f v = i

omit [Fintype V] in
lemma siteTones.present (a : i ∈ siteTones A v) : (tonePart A v i).Nonempty := by
  obtain ⟨f,u,w⟩ := Finset.mem_image.mp a
  exact ⟨f,Finset.mem_filter.mpr ⟨u,w⟩⟩

omit [IsDomain K] in
lemma sampleSum.part (A : Finset (V → Hue)) (Q : (V → Hue) → K)
    (z : Hue → K) (m : V → ℕ) (v : V) (i : Hue) :
    sampleSum A (stripWeight z v ((siteTones A v).erase i) Q) z m =
      sampleSum (tonePart A v i) Q z m *
        ∏ c ∈ (siteTones A v).erase i, (z i - z c) := by
  unfold sampleSum tonePart
  rw [Finset.sum_filter,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f u
  by_cases w : f v = i
  · simp only [stripWeight,w,ite_true,mul_assoc]
  have h : f v ∈ (siteTones A v).erase i :=
    Finset.mem_erase.mpr ⟨w,Finset.mem_image.mpr ⟨f,u,rfl⟩⟩
  have o : (∏ c ∈ (siteTones A v).erase i, (z (f v)-z c)) = 0 :=
    Finset.prod_eq_zero h (sub_self _)
  simp [stripWeight,o,w]

lemma sampleSum.raise_part (l : Injective z)
    (e : sampleSum (tonePart A v i) Q z m ≠ 0) :
    ∃ r : V → ℕ, sampleSum A Q z r ≠ 0 ∧ (∑ a, r a) ≤ (∑ a, m a) + ((siteTones A v).erase i).card ∧
      (∀ a, a ≠ v → r a = m a) ∧ r v ≤ m v + ((siteTones A v).erase i).card := by
  apply sampleSum.raise (v:=v) (T:=(siteTones A v).erase i)
  rw [sampleSum.part]
  exact mul_ne_zero e (Finset.prod_ne_zero_iff.mpr fun _ t =>
    sub_ne_zero.mpr (l.ne (Finset.mem_erase.mp t).1.symm))
end Frontier

end Xinghan.Plane
