import SpinParity

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

variable {a b c d i x y : V} {T : Tables V} {f g : V → Hue}


lemma short_light (ea : (f a).1 = false) (eb : (f b).1 = false) (ei : (f i).1 = true) :
    weight (f ∘ short a i b) = if f a = f b then -6 else 6 := by
  obtain ⟨_,t,r⟩ := black_back eb
  rw [short_weight,black_front _ ea,left_zero _ _ ei,(light_mid _ ei).1,t,r]
  calc
    _ = -6 * (shade (f a).2 * shade (f b).2) := by ring
    _ = _ := by rw [shade_product (ea.trans eb.symm)]; split <;> norm_num

variable [Fintype V]

def extra (R : V → V → Prop) (T : Tables V) (a i b : V) :=
  ((T.filter (dark R a b)).filter (fun f => f a = f b ∧ (f i).1 = true)).card

lemma short_exact (e : Kempe.Adj R a i) (k : Kempe.Adj R i b)
    (p : Kempe.Proper R f) (h : dark R a b f) :
    weight (f ∘ short a i b) + (if f a = f b ∧ (f i).1 = true then 24 else 0) =
      if f a = f b then 18 else 6 := by
  by_cases j : (f i).1 = true
  · rw [short_light h.2 (dark_end h) j]
    by_cases g : f a = f b <;> norm_num [j,g]
  have u := Bool.eq_false_of_not_eq_true j
  have n := proper_diff p e
  have y := three_bits _ _ _ (h.2.trans u.symm) ((dark_end h).trans u.symm) n (proper_diff p k)
  have q := short_same h.2 u n
  rw [ite_eq_left y,ite_eq_right (fun v => j v.2),add_zero,short_weight,←y]
  rwa [short_weight] at q

theorem extra_cost (z : Pent R a c d b i) (m : Flexible (allEdges R) T)
    (p : ∀ f ∈ T, Kempe.Proper R f) :
    T.card + 24 * extra R T a i b = 18 * sCount R T a b + 6 * dCount R T a b := by
  let U := T.filter (dark R a b)
  have w : (∑ f ∈ U, weight (f ∘ short a i b)) = (T.card : ℚ) :=
    dark_only (j:=0) (k:=2) (short_rim z) m (by intro j; omega) (by intro j; omega)
  have v : (∑ f ∈ U, if f a = f b ∧ (f i).1 = true then (24 : ℚ) else 0) =
      (extra R T a i b : ℚ) * 24 := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rfl
  have eq := Finset.sum_congr (s₁:=U) rfl (fun f t =>
    short_exact z.near z.far (p f (Finset.mem_filter.mp t).1) (Finset.mem_filter.mp t).2)
  rw [Finset.sum_add_distrib,w,v,tariff] at eq
  rw [mul_comm 24,mul_comm 18,mul_comm 6]
  exact_mod_cast eq

theorem extra_eq (z : Pent R a c d b i) (m : Flexible (allEdges R) T)
    (p : ∀ f ∈ T, Kempe.Proper R f) :
    6 * sCount R T a b = coinc T a b + 6 * extra R T a i b := by
  have e := extra_cost z m p
  have r := pair_identity m a b
  omega

end Spin

end Xinghan.Plane
