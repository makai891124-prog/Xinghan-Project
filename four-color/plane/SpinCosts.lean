import SpinPrices

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

variable {a b c d i x y : V} {T : Tables V} {f g : V → Hue}

lemma shade_product {u v : Hue} (e : u.1 = v.1) :
    shade u.2 * shade v.2 = if u = v then 1 else -1 := by
  by_cases h : u = v
  · rw [ite_eq_left h,h,sq_shade]
  rw [ite_eq_right h,flip_shade e h,mul_neg,sq_shade]

lemma long_cost (ea : (f a).1 = false) (eb : (f b).1 = false)
    (ec : (f c).1 = true) (ed : (f d).1 = true) (cd : f c ≠ f d) :
    weight (f ∘ long a c d b) = if f a = f b then -30 else 30 := by
  obtain ⟨_,t,r⟩ := black_back eb
  have u := shade_product (ec.trans ed.symm)
  rw [ite_eq_right cd] at u
  rw [long_weight,black_front _ ea,left_zero _ _ ec,(light_mid _ ec).1,
    (light_mid _ ed).1,(light_mid _ ed).2,t,r]
  calc
    _ = (-18 + 12 * (shade (f c).2 * shade (f d).2)) *
        (shade (f a).2 * shade (f b).2) := by ring
    _ = _ := by
      rw [u,shade_product (ea.trans eb.symm)]
      split <;> norm_num

lemma short_same (ea : (f a).1 = false) (ei : (f i).1 = false) (n : f a ≠ f i) :
    weight (f ∘ short a i a) = 18 := by
  obtain ⟨s,t,_⟩ := black_back ea
  rw [short_weight,black_front _ ea,black_front _ ei,dark_mid _ ei,s,t,
    flip_shade (ea.trans ei.symm) n]
  calc
    _ = 8 + 10 * (shade (f a).2 * shade (f a).2) := by ring
    _ = 18 := by rw [sq_shade]; norm_num

lemma short_diff (ea : (f a).1 = false) (eb : (f b).1 = false) (ei : (f i).1 = true)
    (n : f a ≠ f b) : weight (f ∘ short a i b) = 6 := by
  obtain ⟨_,t,r⟩ := black_back eb
  rw [short_weight,black_front _ ea,left_zero _ _ ei,(light_mid _ ei).1,t,r]
  calc
    _ = -6 * (shade (f a).2 * shade (f b).2) := by ring
    _ = 6 := by rw [shade_product (ea.trans eb.symm),ite_eq_right n]; norm_num

end Spin

end Xinghan.Plane
