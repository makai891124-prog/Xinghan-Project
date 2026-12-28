import FifteenContactDistance

/-!
八对相邻的读数列。一个提问至多分开其中一对，重复八问达到其下界。
-/
namespace Xinghan.Marked.Contact.Fault

def copies : Nat → List Kind
  | 0 => []
  | n+1 => eight ++ copies n

theorem copy_length (n : Nat) : (copies n).length = 8*n := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [copies,List.length_append,h,show eight.length=8 by rfl]
    omega

theorem repeated (x y : Kind) (h : x≠y) (n : Nat) :
    n ≤ dist x y (copies n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [copies,dist_append]
    have m := positive x y eight h fixed_upper
    omega

def top : Kind := .two none
def mid : Kind := .one none

def eightLoad (q : Kind) : Nat :=
  high q + weight mid a b c mid q + fee q (ask .silent q) 1 .zero

theorem capacity (q : Kind) : eightLoad q ≤ 1 := by
  cases q with
  | one l | two l =>
    cases l with
    | none => decide
    | some i => cases i <;> decide
  | _ => decide

def sum8 (s : List Kind) :=
  dist top u s + dist top v s + dist top w s + dist top .three s +
  dist mid a s + dist mid b s + dist mid c s + dist .silent .zero s

theorem quota (s : List Kind) : sum8 s ≤ s.length := by
  induction s with
  | nil => simp [sum8,dist]
  | cons q s ih =>
    have f := capacity q
    have j : fee q (ask mid q) 1 mid = 0 := by simp [fee]
    simp only [sum8,dist,eightLoad,weight,high,List.length_cons,top,mid] at f ih j ⊢
    omega

theorem needed {n : Nat} {l : List Kind} (bound : ∀ x y, x ≠ y → n ≤ dist x y l) :
    8*n ≤ l.length := by
  have h0 := bound top u (by decide)
  have h1 := bound top v (by decide)
  have h2 := bound top w (by decide)
  have h3 := bound top .three (by decide)
  have h4 := bound mid a (by decide)
  have h5 := bound mid b (by decide)
  have h6 := bound mid c (by decide)
  have h7 := bound .silent .zero (by decide)
  have m := quota l
  unfold sum8 at m
  omega

theorem schedule_lower {e l} (h : Reads e l) : 8*(2*e+1) ≤ l.length :=
  needed ((apart e l).mp h)

theorem schedule_upper (e : Nat) : Reads e (copies (2*e+1)) :=
  (apart _ _).mpr fun x y ne => repeated x y ne _

theorem fixed_exact (e t : Nat) :
    (∃ l, Reads e l ∧ l.length ≤ t) ↔ 8*(2*e+1) ≤ t := by
  constructor
  · rintro ⟨l,h,f⟩
    exact Nat.le_trans (schedule_lower h) f
  intro h
  exact ⟨_,schedule_upper e,by rwa [copy_length]⟩

theorem two_budgets (e t : Nat) :
    (robust e t ↔ 5*(e+1) ≤ t) ∧
    ((∃ l, Reads e l ∧ l.length ≤ t) ↔ 8*(2*e+1) ≤ t) :=
  ⟨adaptive_exact e t, fixed_exact e t⟩

end Xinghan.Marked.Contact.Fault
