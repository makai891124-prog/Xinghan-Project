import RimProbeFieldSite

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K]
variable {i j k : Hue} {f g : V → Hue} {r : K} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {W : V → Hue → K} {p : (V → Hue) → K}


def edgeReading (E : Finset (V × V)) (z : Hue → K) (f : V → Hue) :=
  ∏ e ∈ E, (z (f e.1) - z (f e.2))

lemma edgeReading.illegal (b : ¬edgeLegal E f) (z : Hue → K) : edgeReading E z f = 0 := by
  unfold edgeLegal at b
  push Not at b
  obtain ⟨e,u,d⟩ := b
  exact Finset.prod_eq_zero u (by simp [d])

variable [Fintype V]

def probeSum (E : Finset (V × V)) (p : (V → Hue) → K)
    (W : V → Hue → K) (z : Hue → K) :=
  ∑ f, p f * siteWeight W f * edgeReading E z f

lemma probeSum.edge_step {a : V × V} (u : a ∉ E) (p : (V → Hue) → K)
    (W : V → Hue → K) (z : Hue → K) :
    probeSum (insert a E) p W z =
      probeSum E p (plant W a.1 z) z - probeSum E p (plant W a.2 z) z := by
  unfold probeSum
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro f _
  rw [siteWeight.plant_at,siteWeight.plant_at]
  simp only [edgeReading,Finset.prod_insert u,←mul_assoc,mul_sub,sub_mul]

theorem probeSum.divisible (t : indifferent i j p) (e : i ≠ j) (d : r ∣ z i - z j)
    (m : ∀ v, splitsAt r i j (W v)) (E : Finset (V × V)) :
    r ^ Fintype.card V ∣ probeSum E p W z := by
  induction E using Finset.induction_on generalizing W with
  | empty =>
    simpa [probeSum,edgeReading,cloudSum,siteWeight] using cloudSum.divisible t e m
  | @insert a D l ih =>
    rw [probeSum.edge_step l]
    exact dvd_sub (ih (plant.splits m d a.1)) (ih (plant.splits m d a.2))
end Frontier

end Xinghan.Plane
