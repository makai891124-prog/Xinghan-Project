import SpinDiagonal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

variable {I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {a b : Bool} {J : I → Prop} {w : I → Hue}

variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T U : Tables V} {f : V → Hue} {p : V → Bool} {t : List I}

lemma minus_fixed (c : Hue) : Q c (unitAt (-1)) = unitAt (-1) := by
  funext h
  have r : (-1:ℚ) + 2 = 1 := by ring
  by_cases e : h = -1
  · subst h
    simp [q_eval,takeStep,unitAt,r]
  by_cases m : h = -2
  · subst h
    simp [q_eval,takeStep,unitAt]
  by_cases u : h = 0
  · subst h
    simp [q_eval,takeStep,unitAt]
  have s : h + 1 ≠ -1 := by omega
  have t : h - 1 ≠ -1 := by omega
  simp [q_eval,takeStep,unitAt,e,s,t]

omit [LinearOrder I] in
lemma line_fixed (J : I → Prop) (w : I → Hue) (t : List I) :
    line J t w (unitAt (-1)) = unitAt (-1) := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    rw [line_cons,compose,ih]
    unfold tile
    split
    · exact minus_fixed _
    · rfl

lemma add_eval (P S : Op) (v : Column) : (P+S) v = P v + S v := rfl

lemma sum_eval {D : Type} (s : Finset D) (P : D → Op) (v : Column) (h : ℤ) :
    (∑ i ∈ s, P i) v h = ∑ i ∈ s, P i v h := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert a t m ih =>
    rw [Finset.sum_insert m,Finset.sum_insert m,add_eval,Pi.add_apply,ih]

variable [Fintype I]

lemma base_value (T : Tables V) (u : I → V) (J : I → Prop) :
    matrixSum T u J (unitAt (-1)) (-1) = (T.card : ℚ) := by
  simp [matrixSum,sum_eval,productAt,line_fixed,unit_value]

lemma at_zero {W : Op} (x : X*W = W*X) (y : Y*W = W*Y) :
    W (unitAt 0) 0 = W (unitAt (-1)) (-1) := by
  have r : (-1:ℚ) + 2 = 1 := by ring
  have a : (Y * W) (unitAt 0) (-1) = W (unitAt 0) 0 := by
    rw [compose,y_eval,show (-1 + 1 : ℤ) = 0 by decide,off_diag x
      (by simp [unitAt] : unitAt 0 (-1 - 1) = 0)]
    simp [r]
  rw [←a,y,compose]
  apply diag x
  simp [y_eval,unitAt,r]

end Spin

end Xinghan.Plane
