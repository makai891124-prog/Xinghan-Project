import FifteenLastDot

/-!
一块薄片的颜色为 x。两种开口装置给出相同的两项公式。
以下证明特征二域中的分式等式。命题 2.29、2.30 的局部泡沫解释见正文。
-/

namespace Xinghan.Marked
open Q

theorem whole_square (x : Q) : x*x*(x*x) = x := by
  rcases x with _|(_|_|_) <;> rfl

theorem recover_ratio (B w : Q) (h : w*w = B) : B*B = w := by
  rw [← h,whole_square]

theorem one_chart (c : Q) (q : c ≠ 0) :
    leading (n := 0) [(.nil,c)] 0 .nil c := by
  refine ⟨by simp,?_,List.mem_cons_self,rfl,q⟩
  intro p u m
  cases p
  exact ⟨trivial,Nat.le_refl _⟩

theorem one_exit {allow : (Points 0 → Q) → Prop} (a : Actual allow)
    (c : Q) (q : c ≠ 0) (k : Nat) (h : 0 < k) :
    hitsAt [(.nil,c)] allow k :=
  (exact_limit a (one_chart c q)).mpr ⟨Nat.zero_le k,fun _ => h⟩

theorem two_bright {u : Q} (h : u ≠ 0) :
    [u,exp .a*u,exp .b*u].countP (fun x => decide (echo x = 1)) = 2 := by
  revert h
  rcases u with _|(_|_|_) <;> decide

variable {R : Type} [Lean.Grind.Field R] [Lean.Grind.IsCharP R 2]

theorem join_handle (m x y z : R) (u : x ≠ y) (v : x ≠ z) :
    m*(x+y)*(x+z)/(x+y) + m*(x+y)*(x+z)/(x+z) = m*(y+z) := by
  have a := char_disjoint u
  have b := char_disjoint v
  grind

theorem join_blind (m x y z : R) :
    m*(x+y)*(x+z)/(y+z) + m*(x+y)*(x+z)/(y+z) = 0 := by grind

theorem handle_dot (m x y z : R) (u : x ≠ y) (v : x ≠ z) :
    m*(x+y)*(x+z)/(x+y) + m*(x+y)*(x+z)/(x+z) = m*x+(x+y+z)*m := by
  rw [join_handle _ _ _ _ u v]
  grind

theorem theta_handle (y z s : R) (d : y ≠ z) :
    ((y*y+s)/(y+z)) + ((z*z+s)/(y+z)) = y+z := by
  have h := char_disjoint d
  grind

theorem orbit_dot (x y z : R) (a : x ≠ y) (b : x ≠ z) (d : y ≠ z) :
    (x/(x+y)+y/(x+y)) + (x/(x+z)+z/(x+z)) + (y/(y+z)+z/(y+z)) = 1 := by
  have u := single_edge (1:R) (char_disjoint a)
  have v := single_edge (1:R) (char_disjoint b)
  have r := single_edge (1:R) (char_disjoint d)
  grind

end Xinghan.Marked
