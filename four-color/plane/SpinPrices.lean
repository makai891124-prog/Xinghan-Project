import SpinBehind

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

variable {a b c d i x y : V} {T : Tables V} {f g : V → Hue}


lemma sorted_three : traceList (Fin 3) = [0,1,2] := by rw [traceList,Fin.sort_univ]; rfl
lemma sorted_four : traceList (Fin 4) = [0,1,2,3] := by rw [traceList,Fin.sort_univ]; rfl

lemma tile_live {I : Type} (i : I) (c : Hue) : tile (live I i) c = Q c :=
  ite_eq_left trivial

lemma short_weight (f : V → Hue) (a i b : V) :
    weight (f ∘ short a i b) = Q (f a) (Q (f i) (Q (f b) (unitAt 0))) 0 := by
  rw [weight,productAt,sorted_three]
  simp only [line,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    tile_live,compose]
  rfl

lemma long_weight (f : V → Hue) (a c d b : V) :
    weight (f ∘ long a c d b) =
      Q (f a) (Q (f c) (Q (f d) (Q (f b) (unitAt 0)))) 0 := by
  rw [weight,productAt,sorted_four]
  simp only [line,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    tile_live,compose]
  rfl

lemma black_front {u : Hue} (v : Column) (h : u.1 = false) :
    Q u v 0 = 2 * (v 0 + shade u.2 * v 1) := by
  simp [q_eval,takeStep,h,oddLevel]

lemma black_back {u : Hue} (h : u.1 = false) :
    Q u (unitAt 0) 0 = 2 ∧ Q u (unitAt 0) 1 = -shade u.2 ∧ Q u (unitAt 0) 2 = 0 := by
  norm_num [q_eval,takeStep,h,oddLevel,unitAt]

lemma light_mid {u : Hue} (v : Column) (h : u.1 = true) :
    Q u v 1 = 3 * (v 1 + shade u.2 * v 2) ∧
    Q u v 2 = -2 * (v 2 + shade u.2 * v 1) := by
  norm_num [q_eval,takeStep,h,oddLevel]

lemma dark_mid {u : Hue} (v : Column) (h : u.1 = false) :
    Q u v 1 = -(v 1 + shade u.2 * v 0) := by
  norm_num [q_eval,takeStep,h,oddLevel]

lemma flip_shade {u v : Hue} (e : u.1 = v.1) (n : u ≠ v) :
    shade v.2 = -shade u.2 := by
  have r : u.2 ≠ v.2 := fun t => n (Prod.ext e t)
  cases a : u.2 <;> cases b : v.2 <;> simp [a,b,shade] at *

lemma sq_shade (b : Bool) : shade b * shade b = 1 := by cases b <;> simp [shade]

end Spin

end Xinghan.Plane
