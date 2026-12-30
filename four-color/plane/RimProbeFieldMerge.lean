import RimProbeFieldCloud

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K]
variable {i j k : Hue} {f g : V → Hue} {r : K} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {W : V → Hue → K} {p : (V → Hue) → K}


def mergedW (i j : Hue) (w : Hue → K) (c : Hue) :=
  w c + (if c = i then w j else 0) - (if c = j then w j else 0)

variable [Fintype V]

lemma merge_one (v : V) (t : ∀ f, p f = p (flipOne v i j f)) (w : Hue → K) :
    (∑ f, p f * mergedW i j w (f v)) = ∑ f, p f * w (f v) := by
  have y : (∑ f, p f * (if f v = i then w j else 0)) =
      ∑ f, p f * (if f v = j then w j else 0) := by
    apply Fintype.sum_equiv (flipOne v i j)
    intro f
    have s : Equiv.swap i j (f v) = j ↔ f v = i := by
      have e : Equiv.swap i j (f v) = Equiv.swap i j i ↔ f v = i :=
        (Equiv.swap i j).injective.eq_iff
      rwa [Equiv.swap_apply_left] at e
    rw [←t f,flipOne.here]
    simp only [s]
  simp only [mergedW,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,y,add_sub_cancel_right]

def cloudSum (p : (V → Hue) → K) (W : V → Hue → K) :=
  ∑ f, p f * ∏ v, W v (f v)

lemma cloudSum.merge (t : indifferent i j p) (v : V) (W : V → Hue → K) :
    cloudSum p (fun u => if u = v then mergedW i j (W u) else W u) =
      cloudSum p W := by
  let q (f : V → Hue) := p f * ∏ u ∈ Finset.univ.erase v, W u (f u)
  have y : ∀ f, q f = q (flipOne v i j f) := by
    intro f
    unfold q
    rw [←t _ _ (flipOne.same v f i j)]
    congr 1
    apply Finset.prod_congr rfl
    intro u h
    rw [flipOne.there (Finset.mem_erase.mp h).1]
  have z : ∀ f : V → Hue, (∏ u, (if u = v then mergedW i j (W u) else W u) (f u)) =
      (∏ u ∈ Finset.univ.erase v, W u (f u)) * mergedW i j (W v) (f v) := by
    intro f
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
    simp only [ite_true]
    congr 1
    apply Finset.prod_congr rfl
    intro u h
    simp [(Finset.mem_erase.mp h).1]
  have s := merge_one v y (W v)
  unfold cloudSum
  simp only [z,←mul_assoc]
  refine s.trans (Finset.sum_congr rfl ?_)
  intro f _
  unfold q
  rw [mul_assoc,Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
end Frontier

end Xinghan.Plane
