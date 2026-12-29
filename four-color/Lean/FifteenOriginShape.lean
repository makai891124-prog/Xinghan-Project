import FifteenOriginSize

/-!
保持所有严格转向和严格坐标顺序。若原图有三点共线，这里没有要求它们移动后仍共线。
-/
namespace Xinghan.Marked.Moving

open Compass

variable {S : Type} {x y : S → Int} {m r : Int} {i j k : S} {A : S → S → Prop}

def span (m : Int) (x : S → Int) := ∀ i j, Inside m (x j - x i)
def ones (u : S → Int) := ∀ i, 0≤u i ∧ u i≤1
def grow (r : Int) (x u : S → Int) (i : S) := r*x i + u i

def orient (x y : S → Int) (i j k : S) :=
  wedge (x j - x i) (y j - y i) (x k - x i) (y k - y i)

def order (x y X Y : S → Int) :=
  ∀ i j k, 0 < orient x y i j k → 0 < orient X Y i j k

def close (r : Int) (x X : S → Int) := ∀ i, r*x i ≤ X i ∧ X i ≤ r*x i+1

variable {u v : S → Int}

theorem offsets (h : ones u) : span 1 u := by
  intro a b
  have p := h a
  have q := h b
  unfold Inside
  omega

theorem growing (s : 4*m+3≤r) (hx : span m x) (hy : span m y) (hu : ones u) (hv : ones v) :
    order x y (grow r x u) (grow r y v) := by
  intro a b c h
  have d (f g : S → Int) (i j : S) :
      grow r f g j - grow r f g i = r*(f j - f i)+(g j - g i) := by
    simp only [grow,Int.mul_sub]
    omega
  simp only [orient,d]
  exact preserve_positive s (hx a b) (hy a b) (hx a c) (hy a c)
    (offsets hu a b) (offsets hv a b) (offsets hu a c) (offsets hv a c) h

theorem near (r : Int) (x : S → Int) (h : ones u) : close r x (grow r x u) := by
  intro a
  have t := h a
  unfold grow
  omega

theorem same_side (s : 2≤r) (h : ones u) (e : x i < x j) :
    grow r x u i < grow r x u j := by
  have b := Int.mul_le_mul_of_nonneg_left (by omega : x i + 1 ≤ x j) (by omega : 0≤r)
  rw [Int.mul_add, Int.mul_one] at b
  have ni := near r x h i
  have nj := near r x h j
  omega

theorem reverse_turn (x y : S → Int) (i j k : S) :
    orient x y i k j = -orient x y i j k := by
  unfold orient wedge
  omega

theorem signed {X Y : S → Int} (h : order x y X Y)
    (d : orient x y i j k ≠ 0) :
    0 < orient X Y i j k ↔ 0 < orient x y i j k := by
  refine ⟨?_,h _ _ _⟩
  intro l
  apply Classical.byContradiction
  intro z
  have q := h i k j (by rw [reverse_turn]; omega)
  rw [reverse_turn] at q
  omega

end Xinghan.Marked.Moving
