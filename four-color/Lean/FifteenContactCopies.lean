import FifteenContactDouble

/-!
固定的每问抄写两位，按两位中实际改变的个数计费。另把可辨认性递归证明展开为真正的二叉提问树。
-/
namespace Xinghan.Marked.Contact.Fault

def twice : List Kind → List Kind
  | [] => []
  | q :: l => q :: q :: twice l

theorem twice_dist (x y : Kind) (l : List Kind) :
    dist x y (twice l) = 2 * dist x y l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [twice,dist,ih]
    omega

theorem four_outputs (q x : Kind) (s : Bool) :
    fee q s 1 x + fee q (!s) 1 x = 1 ∧
    fee q s 1 x + fee q s 1 x = 2*fee q s 1 x := by
  cases s <;> cases h : ask x q <;> simp [fee,h]

theorem fixed_double (r t : Nat) :
    (∃ l, Reads r (twice l) ∧ l.length ≤ t) ↔ 8*(r+1) ≤ t := by
  constructor
  · rintro ⟨l,h,bound⟩
    apply Nat.le_trans _ bound
    apply needed
    intro x y ne
    have m := (apart _ _).mp h x y ne
    rw [twice_dist] at m
    omega
  intro m
  refine ⟨copies (r+1), (apart _ _).mpr ?_,by rwa [copy_length]⟩
  intro x y ne
  have a₁ := repeated x y ne (r+1)
  rw [twice_dist]
  omega

theorem costs (r t : Nat) :
    (Double all r nil t ↔ 5*(r/2+1)+r%2 ≤ t) ∧
    ((∃ l, Reads r (twice l) ∧ l.length ≤ t) ↔ 8*(r+1) ≤ t) :=
  ⟨double_exact r t, fixed_double r t⟩


end Xinghan.Marked.Contact.Fault
