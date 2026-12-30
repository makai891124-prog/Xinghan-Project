import SpinCosts

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

variable {a b c d i x y : V} {T : Tables V} {f g : V → Hue}

lemma three_bits (x y t : Hue) (p : x.1 = t.1) (q : y.1 = t.1)
    (h : x ≠ t) (k : t ≠ y) : x = y := by
  apply Prod.ext (p.trans q.symm)
  have s : x.2 ≠ t.2 := fun e => h (Prod.ext p e)
  have r : y.2 ≠ t.2 := fun e => k.symm (Prod.ext q e)
  cases a : x.2 <;> cases b : y.2 <;> cases c : t.2 <;> simp [a,b,c] at *

lemma spare_bit (r : usesAll a c d b i f) (h : f a = f b)
    (v : (f c).1 = true) (w : (f d).1 = true) : (f i).1 = false := by
  have s : f a ≠ (false,!(f a).2) := by
    intro e
    have q := congrArg Prod.snd e
    cases t : (f a).2 <;> simp [t] at q
  rcases r (false,!(f a).2) with e|e|e|e|e
  · exact (s e).elim
  · simp [e] at v
  · simp [e] at w
  · exact (s (h.trans e)).elim
  · exact congrArg Prod.fst e

variable [Fintype V]

lemma short_cost (z : Pent R a c d b i) (m : Flexible (allEdges R) T)
    (p : Kempe.Proper R f) (r : ∀ g ∈ T, usesAll a c d b i g) (t : f ∈ T)
    (h : dark R a b f) : weight (f ∘ short a i b) = if f a = f b then 18 else 6 := by
  have n := proper_diff p z.near
  by_cases y : f a = f b
  · obtain ⟨v,w⟩ := light_pair z m r t h
    rw [ite_eq_left y,short_weight,←y]
    have q := short_same h.2 (spare_bit (r f t) y v w) n
    rwa [short_weight] at q
  have e : (f i).1 = true := Bool.eq_true_of_not_eq_false (fun j =>
    y (three_bits _ _ _ (h.2.trans j.symm) ((dark_end h).trans j.symm) n (proper_diff p z.far)))
  rw [ite_eq_right y]
  exact short_diff h.2 (dark_end h) e y

end Spin

end Xinghan.Plane
