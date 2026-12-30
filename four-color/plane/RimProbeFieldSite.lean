import RimProbeFieldDivide

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K]
variable {i j k : Hue} {f g : V → Hue} {r : K} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {W : V → Hue → K} {p : (V → Hue) → K}


lemma splitsAt.times {w : Hue → K} (s : splitsAt r i j w) (e : r ∣ z i - z j) :
    splitsAt r i j (fun c => w c * z c) := by
  constructor
  · have u := dvd_mul_of_dvd_right e (w i)
    have d := dvd_mul_of_dvd_left s.1 (z j)
    rw [mul_sub] at u
    rw [add_mul] at d
    rw [show w i * z i + w j * z j =
      (w i * z i - w i * z j) + (w i * z j + w j * z j) by rw [←add_assoc,sub_add_cancel]]
    exact dvd_add u d
  intro c a b
  exact dvd_mul_of_dvd_left (s.2 c a b) _

def plant (W : V → Hue → K) (a : V) (z : Hue → K) (v : V) (c : Hue) :=
  W v c * (if v = a then z c else 1)

lemma plant.splits (s : ∀ v, splitsAt r i j (W v)) (t : r ∣ z i - z j) (a v : V) :
    splitsAt r i j (plant W a z v) := by
  change splitsAt r i j (fun c => W v c * (if v = a then z c else 1))
  by_cases h : v = a
  · subst v
    simp only [ite_true]
    exact (s a).times t
  simp only [h,ite_false,mul_one]
  exact s v

variable [Fintype V]

def siteWeight (W : V → Hue → K) (f : V → Hue) :=
  ∏ v, W v (f v)

lemma siteWeight.plant_at (W : V → Hue → K) (a : V) (z : Hue → K) (f : V → Hue) :
    siteWeight (plant W a z) f = siteWeight W f * z (f a) := by
  simp only [siteWeight,plant,Finset.prod_mul_distrib]
  simp
end Frontier

end Xinghan.Plane
