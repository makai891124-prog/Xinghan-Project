import SpinPass

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

variable {I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {a b : Bool} {J : I → Prop} {w : I → Hue}

def tile (p : Prop) (c : Hue) : Op := if p then Q c else 1

def line (J : I → Prop) (t : List I) (w : I → Hue) : Op :=
  (t.map fun i => tile (J i) (w i)).prod

def untilAt (b : Bool) (d : I → Prop) (w : I → Hue) : I → Hue :=
  fun i => if d i then invert b (w i) else w i

def edgeTerm (J : I → Prop) (t : List I) (b : Bool) (w : I → Hue)
    (i : I) (d : I → Prop) : Op :=
  twist (lane b (w i)) (line J t (untilAt b d w))

def change (J : I → Prop) (t : List I) (b : Bool) (w : I → Hue) (i : I) : Op :=
  edgeTerm J t b w i (· ≤ i) - edgeTerm J t b w i (· < i)

lemma tile_pass (b : Bool) (p : Prop) (c : Hue) :
    axis b * tile p c - tile p (invert b c) * axis b =
    twist (lane b c) (tile p (invert b c)) - twist (lane b c) (tile p c) := by
  by_cases h : p
  · simpa only [tile,ite_eq_left h] using pass b c
  · simp [tile,h]

omit [LinearOrder I] in
lemma line_cons (i : I) (J : I → Prop) (t : List I) (w : I → Hue) :
    line J (i::t) w = tile (J i) (w i) * line J t w := by
  simp [line]

lemma twist_right (c : Bool) (P S : Op) : twist c P * S = twist c (P*S) := by
  cases c
  · rfl
  · exact neg_mul P S

lemma twist_left (c : Bool) (P S : Op) : P * twist c S = twist c (P*S) := by
  cases c
  · rfl
  · exact mul_neg P S

omit [LinearOrder I] in
lemma line_congr {t : List I} {w w' : I → Hue}
    (h : ∀ i ∈ t, J i → w i = w' i) : line J t w = line J t w' := by
  unfold line
  congr 1
  apply List.map_congr_left
  intro i m
  by_cases u : J i
  · rw [h _ m u]
  · simp [tile,u]

lemma initial_change {t : List I} (d : ∀ k ∈ t, i < k) :
    change J (i::t) b w i =
      (axis b * tile (J i) (w i) - tile (J i) (invert b (w i)) * axis b) * line J t w := by
  have left : line J t (untilAt b (· ≤ i) w) = line J t w := by
    apply line_congr
    intro k m _
    simp [untilAt,not_le_of_gt (d k m)]
  have right : line J t (untilAt b (· < i) w) = line J t w := by
    apply line_congr
    intro k m _
    simp [untilAt,not_lt_of_ge (d k m).le]
  rw [change,edgeTerm,edgeTerm,line_cons,line_cons,left,right,tile_pass,sub_mul,
    twist_right,twist_right]
  simp [untilAt]

lemma later_change (t : List I) (d : i < k) :
    change J (i::t) b w k = tile (J i) (invert b (w i)) * change J t b w k := by
  unfold change edgeTerm
  rw [line_cons,line_cons,mul_sub,twist_left,twist_left]
  simp [untilAt,d,d.le]

theorem telescope (J : I → Prop) (b : Bool) (w : I → Hue)
    (t : List I) (ht : t.Pairwise (· < ·)) :
    axis b * line J t w - line J t (invert b ∘ w) * axis b =
    ∑ i ∈ t.toFinset, change J t b w i := by
  induction t with
  | nil => simp [line]
  | cons i t ih =>
    obtain ⟨d,q⟩ := List.pairwise_cons.mp ht
    have m : i ∉ t.toFinset := fun e => (lt_irrefl _) (d i (List.mem_toFinset.mp e))
    have h : (∑ k ∈ t.toFinset, change J (i::t) b w k) =
        tile (J i) (invert b (w i)) * ∑ k ∈ t.toFinset, change J t b w k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k mk => later_change t (d k (List.mem_toFinset.mp mk)))
    rw [List.toFinset_cons,Finset.sum_insert m,initial_change d,h,←ih q,line_cons,line_cons,
      comp_apply,mul_sub,sub_mul]
    simp only [mul_assoc]
    abel

end Spin

end Xinghan.Plane
