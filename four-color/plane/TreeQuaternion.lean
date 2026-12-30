import TreeRun

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

/-- A signed basis element of the quaternion group. The last two
    bits give i^p j^q. The first bit records a minus sign. -/
abbrev Unit8 := Bool × Hue

def axis (n : Digit) : Hue :=
  if n = 0 then (true,false) else if n = 1 then (false,true) else (true,true)

def spinSign (n : Digit) : Bool := decide (n = 2)

def vec (u v : Hue) : Hue := (u.1 ^^ v.1,u.2 ^^ v.2)

def twist (u v : Hue) : Bool :=
  (u.1 && v.1) ^^ (u.2 && v.1) ^^ (u.2 && v.2)

def times (x y : Unit8) : Unit8 :=
  (x.1 ^^ y.1 ^^ twist x.2 y.2,vec x.2 y.2)

def oneQ : Unit8 := (false,false,false)

lemma vec_assoc : ∀ i j k, vec (vec i j) k = vec i (vec j k) := by
  intro i j k
  simp only [vec,Bool.xor_assoc]
lemma xor_swap (a b c : Bool) : (a ^^ (b ^^ c)) = (b ^^ (a ^^ c)) := by
  rw [←Bool.xor_assoc,Bool.xor_comm a b,Bool.xor_assoc]

lemma cocycle : ∀ i j k, (twist i j ^^ twist (vec i j) k) =
    (twist j k ^^ twist i (vec j k)) := by
  intro i j k
  simp only [twist,vec,Bool.and_xor_distrib_left,Bool.and_xor_distrib_right]
  simp only [Bool.xor_assoc,Bool.xor_comm,xor_swap]

lemma xor_rearrange : ∀ a b c p q u v : Bool, (p ^^ q) = (u ^^ v) →
    ((((a ^^ b) ^^ p) ^^ c) ^^ q) = ((a ^^ ((b ^^ c) ^^ u)) ^^ v) := by
  intro a b c p q u v h
  calc
    _ = ((a ^^ b ^^ c) ^^ (p ^^ q)) := by simp only [Bool.xor_comm,xor_swap]
    _ = _ := by rw [h]; simp only [Bool.xor_comm,xor_swap]

theorem times_assoc (x y z : Unit8) : times (times x y) z = times x (times y z) :=
  Prod.ext (xor_rearrange x.1 y.1 z.1 _ _ _ _ (cocycle x.2 y.2 z.2)) (vec_assoc x.2 y.2 z.2)

lemma one_times : ∀ u, times oneQ u = u := by decide
lemma times_one : ∀ u, times u oneQ = u := by decide

lemma axis_inj : Injective axis := by
  have h : ∀ i j, axis i = axis j → i = j := by decide
  exact fun _ _ => h _ _

lemma quaternion_gate : ∀ a v : Digit, v ≠ 0 →
    twist (axis (a+v)) (axis (a-v)) = spinSign v ∧
    vec (axis (a+v)) (axis (a-v)) = axis a := by decide

def product : List Digit → Unit8
  | [] => oneQ
  | a :: w => times (false,axis a) (product w)

lemma product_append (p q : List Digit) :
    product (p ++ q) = times (product p) (product q) := by
  induction p with
  | nil => rw [List.nil_append,product,one_times]
  | cons a p ih => rw [List.cons_append,product,product,ih,times_assoc]

def parity : (T : Shape) → Field T → Bool
  | leaf, _ => false
  | fork l r, x => parity l (lhs x) ^^ parity r (rhs x) ^^ spinSign (pivot x)

theorem product_labels (T : Shape) (x : Field T) (h : alive x) (a : Digit) :
    product (labels T x a) = (parity T x,axis a) := by
  induction T generalizing a with
  | leaf => exact times_one _
  | fork l r il ir =>
    obtain ⟨f,c,g⟩ := (alive_iff x).mp h
    obtain ⟨n,k⟩ := quaternion_gate a _ c
    rw [labels,product_append,il _ f,ir _ g,parity,times]
    simp only [n,k]

end Canopy

end Xinghan.Plane
