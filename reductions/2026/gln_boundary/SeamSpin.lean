import SeamBinary
import SeamClean

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary


open Classical
variable {n m : ℕ} {K : Type} [Field K]

def pinDigit (i : Fin m) (a : D) : Word m := fun j => if j=i then a else 0

/-- One local choice adds a permutation of 0, 1, 2 to the three slots.
    Separate slots may point to the same edge. -/
def Side.kick (s : Side 0 m) (v : Fin s.vertices) (q : Phase) : Word m :=
  ∑ i, pinDigit (s.edgeAt v i) (heights q i + 2)

def Side.passes (s : Side 0 m) (v : Fin s.vertices) (x : Word m) : Prop :=
  Function.Injective (s.atSlot (fun _ => 0) x v)

namespace Palette
variable (p : Palette K)
open Matrix

lemma pin_mark (i : Fin m) (a : D) (x : Word m) :
    p.mark (pinDigit i a) x = p.c (x i) ^ a.val := by
  rw [mark,Fintype.prod_eq_single i]
  · simp [pinDigit]
  intro j hj
  simp [pinDigit,hj]

lemma kick_value (s : Side 0 m) (v : Fin s.vertices) (q : Phase) (x : Word m) :
    p.mark (s.kick v q) x = p.amplitude q (s.atSlot (fun _ => 0) x v) := by
  rw [Side.kick,amplitude,Fin.sum_univ_three,Fin.prod_univ_three]
  simp only [p.mark_add,p.pin_mark,s.closed_slots,Fin.val_add,p.power_reduce]
  rfl

lemma mark_sum (d : Word m) :
    (∑ x, p.mark d x) = if d=0 then 1 else 0 := by
  have h := p.orthogonal d (0 : Word m)
  have hh (x : Word m) :
      p.twist x * p.mark d x * p.mark (turn 0) x = p.mark d x := by
    rw [mul_comm (p.twist x),mul_assoc,← p.mark_rev]
    simp [mark]
  simpa only [hh] using h

/-- The sparse update does not refer to a colour variable. -/
def localMatrix (K : Type) [Field K] (s : Side 0 m) (v : Fin s.vertices) : FM K m :=
  Matrix.of fun a b => ∑ q, if a + s.kick v q = b then 1 else 0

theorem local_convolution (s : Side 0 m) (v : Fin s.vertices) :
    localMatrix K s v = p.testMatrix (s.passes v) := by
  ext a b
  rw [p.test_entry]
  have eq (x : Word m) :
      (if s.passes v x then p.mark (a-b) x else 0) =
      ∑ q, p.mark (a-b+s.kick v q) x := by
    simp only [p.mark_add,p.kick_value,← Finset.mul_sum,← p.vertex_transform,Side.passes]
    by_cases h : Function.Injective (s.atSlot (fun _ => 0) x v) <;> simp [h]
  simp only [eq]
  rw [Finset.sum_comm,localMatrix,of_apply]
  apply Finset.sum_congr rfl
  intro q _
  rw [p.mark_sum]
  simp only [show a-b+s.kick v q = 0 ↔ a+s.kick v q = b by
    rw [sub_add_eq_add_sub,sub_eq_zero]]

include p in
theorem local_commute (s : Side 0 m) (v w : Fin s.vertices) :
    localMatrix K s v * localMatrix K s w = localMatrix K s w * localMatrix K s v := by
  rw [p.local_convolution,p.local_convolution,p.test_comm]

include p in
theorem local_idem (s : Side 0 m) (v : Fin s.vertices) :
    localMatrix K s v * localMatrix K s v = localMatrix K s v := by
  rw [p.local_convolution,p.test_idem]

def sweep (K : Type) [Field K] (s : Side 0 m) (order : List (Fin s.vertices)) : FM K m :=
  (order.map (localMatrix K s)).prod

theorem sweep_eq (s : Side 0 m) (order : List (Fin s.vertices)) :
    sweep K s order = p.testMatrix (fun x => ∀ v ∈ order, s.passes v x) := by
  induction order with
  | nil =>
    simp only [sweep,List.map_nil,List.prod_nil,List.not_mem_nil,false_implies,implies_true]
    ext a b
    rw [p.test_entry,Matrix.one_apply]
    simp [p.mark_sum,sub_eq_zero]
  | cons v l ih =>
    change localMatrix K s v * sweep K s l = _
    rw [ih,p.local_convolution,p.test_inter]
    congr 1
    funext x
    simp

theorem sweep_all (s : Side 0 m) (order : List (Fin s.vertices)) (ho : ∀ v, v ∈ order) :
    sweep K s order = p.returnMap s := by
  rw [p.sweep_eq,p.return_test]
  congr 1
  funext x
  simp [ho,Side.passes,Side.Proper]

include p in
theorem sweep_rank (s : Side 0 m) (order : List (Fin s.vertices)) (ho : ∀ v, v ∈ order) :
    (sweep K s order).rank = Fintype.card {x // s.Proper (fun _ => 0) x} := by
  rw [p.sweep_all _ _ ho,p.return_rank]

end Palette
end Xinghan.Boundary
