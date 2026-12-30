import SpinAverage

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

omit [LinearOrder I] in
lemma inactive (J : I → Prop) (w : I → Hue) (t : List I) (a : ∀ k ∈ t, ¬ J k) :
    line J t w = 1 := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    rw [line_cons,ih (fun k h => a k (List.mem_cons_of_mem i h))]
    simp [tile,a i (by simp)]

lemma line_split (k : I) (w : I → Hue) (t : List I) (h : t.Pairwise (· < ·)) :
    line (live I) t w = line (· < k) t w * line (k ≤ ·) t w := by
  induction t with
  | nil => simp [line]
  | cons i t ih =>
    obtain ⟨d,r⟩ := List.pairwise_cons.mp h
    rw [line_cons,ih r,line_cons,line_cons]
    by_cases e : i < k
    · simp [tile,live,e,not_le_of_gt e,mul_assoc]
    · have a : ∀ j ∈ t, ¬ j < k := fun j mj => not_lt_of_ge
        (le_trans (le_of_not_gt e) (d j mj).le)
      rw [inactive _ w t a]
      simp [tile,live,e,le_of_not_gt e]

lemma start_zero (m : (w k).1 = true) (t : List I) (h : t.Pairwise (· < ·))
    (r : k ∈ t) (B : I → Prop) (a : B k) (q : ∀ i, i < k → ¬B i) (v : Column) :
    line B t w v 0 = 0 := by
  induction t with
  | nil => simp at r
  | cons i t ih =>
    obtain ⟨d,g⟩ := List.pairwise_cons.mp h
    rw [line_cons,compose]
    rcases List.mem_cons.mp r with e|e
    · subst i
      rw [tile,ite_eq_left a]
      exact left_zero _ _ m
    · rw [tile,ite_eq_right (q i (d _ e))]
      exact ih g e

end Spin

end Xinghan.Plane
