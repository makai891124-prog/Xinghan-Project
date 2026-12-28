import FifteenJetShift

/-!
四点中心系数对 D 的全部中段选择相同。标记是列表，重复位置照算。只按点落在左、右与中间的数目划分。
-/
namespace Xinghan.Marked.Contact.Span.Reach.Tangent
open Q
variable {n : Nat}

open EndFilm

abbrev Tags (n : Nat) := List (Fin n × Slot)

def lpart (k : EndFilm) (l : List Core) :=
  (μL k).integrate fun t => liftAll (l.map fun i => xL k i t)

def rpart (l : List TailEdge) :=
  μR.integrate fun t => liftAll (l.map fun j => xR j t)

def hpart (w : Word n) (s : Tags n) :=
  liftAll (s.map fun e => output (w e.1) e.2)

def value (k : EndFilm) (w : Word n) (l : List Core) (r : List TailEdge) (s : Tags n) :=
  mul (seam (lpart k l) (rpart r)) (hpart w s)

@[simp]
theorem unit_right (x : Jet) : mul x (1,0)=x := by simp [mul]
@[simp]
theorem kill_zero (x : Jet) : mul (0,0) x=(0,0) := by simp [mul]
@[simp]
theorem kill_right (x : Jet) : mul x (0,0)=(0,0) := by rw [mul_comm,kill_zero]
@[simp]
theorem l1 (k i) : lpart k [i]=lval k i := by simp [lpart,lval,Measure.single,liftAll]
@[simp]
theorem r1 (j) : rpart [j]=rval j := by simp [rpart,rval,Measure.single,liftAll]
@[simp]
theorem l2 (k i j) :
    lpart k [i,j]=(μL k).two (xL k i) (xL k j) := by simp [lpart,Measure.two,liftAll]
@[simp]
theorem r2 (i j) :
    rpart [i,j]=μR.two (xR i) (xR j) := by simp [rpart,Measure.two,liftAll]

theorem absentL (k) (w : Word n) (r s) :
    value k w [] r s=(0,0) := by
  unfold value seam
  rw [show lpart k []=(0,0) from noL k,kill_zero,kill_zero]

theorem absentR (k) (w : Word n) (l s) :
    value k w l [] s=(0,0) := by
  unfold value seam
  rw [show rpart []=(0,0) from noR,show bar (0,0)=(0,0) from rfl,kill_right,kill_zero]

theorem through2 (k) (w : Word n) (i j) :
    lo (value k w [i] [j] [])=joint (L k i) (R j) := by
  simp [value,hpart,liftAll]
  simp [lo,seam,mul,bar,const_left,const_right,joint]

theorem through4 (w v : Word n) (l : List Core) (r : List TailEdge) (s : Tags n)
    (count : l.length+r.length+s.length=4) :
    hi (value D w l r s)=hi (value D v l r s) := by
  cases l with
  | nil => rw [absentL,absentL]
  | cons i l =>
    cases r with
    | nil => rw [absentR,absentR]
    | cons j r =>
      cases s with
      | nil => rfl
      | cons x s =>
        have p := one_switch x.2 (w x.1) (v x.1)
        cases l with
        | cons a l =>
          have q : l=[] ∧ r=[] ∧ s=[] := by
            simp only [List.length_cons] at count
            simp only [← List.length_eq_zero_iff]; omega
          rcases q with ⟨rfl,rfl,rfl⟩
          simp only [value,l2,r1,hpart,List.map,liftAll,unit_right]
          exact loss _ p (vanish2 (onLeft i a) (right_line j))
        | nil =>
          cases r with
          | cons a r =>
            have q : r=[] ∧ s=[] := by
              simp only [List.length_cons,List.length_nil] at count
              simp only [← List.length_eq_zero_iff]; omega
            rcases q with ⟨rfl,rfl⟩
            simp only [value,l1,r2,hpart,List.map,liftAll,unit_right]
            exact loss _ p (vanish3 (left_line i) (onRight j a))
          | nil =>
            cases s with
            | nil => simp at count
            | cons y s =>
              have q : s=[] := by
                simp only [List.length_cons,List.length_nil] at count
                rw [← List.length_eq_zero_iff];omega
              subst s
              simp only [value,l1,r1,hpart,List.map,liftAll,unit_right]
              exact two_tags i j p (one_switch y.2 (w y.1) (v y.1))

end Xinghan.Marked.Contact.Span.Reach.Tangent
