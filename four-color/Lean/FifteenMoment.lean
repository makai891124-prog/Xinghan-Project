import FifteenWhole
import FifteenSplice

/-!
固定一个三价点的有序三色，剩余整体转动和镜像一共六次。
每一项为零次齐次式，三次公共转动同值，另三次给出平方。相加即迹。
这里的信号允许任意个四值坐标。先在一项上求和，尚未使用最高次。
-/

namespace Xinghan.Marked
open Q

def echo (a : Q) := a + a*a

theorem six_echo (u : Q) : (u+u+u)+(u*u+u*u+u*u) = echo u := by
  simp [doubleQ,echo]

theorem echo_add (x y : Q) : echo (x+y) = echo x + echo y := by
  rw [echo,square_add,swapAdd]; rfl

theorem echo_bit (x : Q) : Bit (echo x) := by
  unfold Bit
  rcases x with _|(_|_|_) <;> decide

theorem echo_null (x : Q) : echo x = 0 ↔ Bit x := by
  unfold Bit
  rcases x with _|(_|_|_) <;> decide

theorem final_three {u : Q} (h : u ≠ 0) :
    (echo u = 0 ∧ echo (exp .a * u) = 1 ∧ echo (exp .b * u) = 1) ∨
    (echo u = 1 ∧ echo (exp .a * u) = 0 ∧ echo (exp .b * u) = 1) ∨
    (echo u = 1 ∧ echo (exp .a * u) = 1 ∧ echo (exp .b * u) = 0) := by
  revert h
  rcases u with _|(_|_|_) <;> decide

def addAnchor (u : Q) := if echo u = 0 then exp .a else (1:Q)

theorem anchor_ok {u : Q} (h : u ≠ 0) : echo (addAnchor u * u) = 1 := by
  revert h
  rcases u with _|(_|_|_) <;> decide

def raisedQ (a : Q) : Nat → Q
  | 0 => 1
  | k+1 => a * raisedQ a k

theorem power_join (a : Q) (i j : Nat) :
    raisedQ a (i+j) = raisedQ a i * raisedQ a j := by
  induction i with
  | zero => simp [raisedQ]
  | succ i ih => rw [Nat.succ_add,raisedQ,ih,raisedQ,massoc]

theorem sum_low {k : Nat} (h : k ≤ 3) :
    fieldSum (fun t => raisedQ t k) = if k = 3 then 1 else 0 := by
  match k with
  | 0 | 1 | 2 | 3 => rfl
  | _+4 => omega

abbrev Powers (n : Nat) := Word Nat n
abbrev Points (n : Nat) := Word Q n
variable {n : Nat}

def wt : {n : Nat} → Powers n → Nat
  | _, .nil => 0
  | _, .cons i t => i + wt t

def underFour : {n : Nat} → Powers n → Prop
  | _, .nil => True
  | _, .cons i t => i ≤ 3 ∧ underFour t

def fillThree : {n : Nat} → Powers n → Powers n
  | _, .nil => .nil
  | _, .cons i t => .cons (3-i) (fillThree t)

theorem fill_size (p : Powers n) (h : underFour p) :
    wt p + wt (fillThree p) = 3*n := by
  induction p with
  | nil => rfl
  | cons i t ih =>
    have u := ih h.2
    have a := h.1
    simp only [wt,fillThree]; omega

theorem fill_small (p : Powers n) : underFour (fillThree p) := by
  induction p with
  | nil => trivial
  | cons i t ih => exact ⟨Nat.sub_le _ _,ih⟩

theorem fill_back (p : Powers n) (h : underFour p) : fillThree (fillThree p) = p := by
  induction p with
  | nil => rfl
  | cons i t ih =>
    have a := h.1
    rw [fillThree,fillThree,ih h.2,show 3-(3-i)=i by omega]

def nmul : {n : Nat} → Powers n → Points n → Q
  | _, .nil, .nil => 1
  | _, .cons i p, .cons x t => raisedQ x i * nmul p t

def collectQ : {n : Nat} → (Points n → Q) → Q
  | 0, g => g .nil
  | _+1, g => fieldSum fun x => collectQ fun t => g (.cons x t)

theorem collect_add (f g : Points n → Q) :
    collectQ (fun t => f t + g t) = collectQ f + collectQ g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [collectQ,ih,field_add]

theorem collect_scale (a : Q) (g : Points n → Q) :
    collectQ (fun t => a * g t) = a * collectQ g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [collectQ,ih,field_scale]

theorem collect_empty (n : Nat) : collectQ (n := n) (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [collectQ,ih]; rfl

def dotPair (p d : Powers n) := collectQ fun x => nmul p x * nmul d x

theorem dot_step (i j : Nat) (p d : Powers n) :
    dotPair (.cons i p) (.cons j d) =
    fieldSum (fun x => raisedQ x (i+j)) * dotPair p d := by
  unfold dotPair
  rw [collectQ]
  simp only [nmul,swapMul (raisedQ _ i) (nmul p _) (raisedQ _ j),← power_join,collect_scale]
  rw [prodQ _ (collectQ _),← field_scale]
  apply congrArg fieldSum
  funext x
  exact prodQ _ _

theorem dot_short (p d : Powers n) (h : wt p + wt d < 3*n) : dotPair p d = 0 := by
  induction p with
  | nil => omega
  | @cons n i t ih =>
    cases d with
    | cons j r =>
      simp only [wt] at h
      rw [dot_step]
      by_cases k : i+j < 3
      · rw [sum_low (Nat.le_of_lt k),ite_eq_right (by omega),zero_mul]
      rw [ih r (by omega),mul0]

theorem dot_exact (p d : Powers n) (h : wt p + wt d ≤ 3*n) (u : dotPair p d ≠ 0) :
    d = fillThree p := by
  induction p with
  | nil => cases d; rfl
  | @cons n i t ih =>
    cases d with
    | cons j r =>
      simp only [wt] at h
      rw [dot_step] at u
      have m : dotPair t r ≠ 0 := by intro a; rw [a,mul0] at u; exact u rfl
      have g : 3*n ≤ wt t + wt r := Nat.le_of_not_gt (fun a => m (dot_short t r a))
      rw [sum_low (show i+j ≤ 3 by omega)] at u
      have v : i+j = 3 := by
        apply Classical.byContradiction
        intro a
        rw [ite_eq_right a,zero_mul] at u
        exact u rfl
      rw [fillThree,ih _ (by omega) m,show j = 3-i by omega]

theorem dot_fill (p : Powers n) (h : underFour p) : dotPair p (fillThree p) = 1 := by
  induction p with
  | nil => rfl
  | cons i t ih =>
    have a := h.1
    rw [fillThree,dot_step,show i+(3-i)=3 by omega,sum_low (by decide),ite_eq_left rfl,
      ih h.2,one_mul]

theorem fill_inj {p q : Powers n} (a : underFour p) (b : underFour q)
    (e : fillThree p = fillThree q) : p = q := by
  rw [← fill_back p a,e,fill_back q b]

end Xinghan.Marked
