import SeamHankel

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)
open Classical
open Matrix Polynomial

def indicator (K : Type) [Field K] (P : Word n → Prop) : Table K n :=
  fun x => if P x then 1 else 0

def testMatrix (P : Word n → Prop) := p.conv (indicator K P)

lemma test_entry (P : Word n → Prop) (a b : Word n) :
    p.testMatrix P a b = ∑ x, if P x then p.mark (a-b) x else 0 := by
  simp [testMatrix,conv,moment,indicator,ite_mul]

lemma test_inter (P Q : Word n → Prop) :
    p.testMatrix P * p.testMatrix Q = p.testMatrix (fun x => P x ∧ Q x) := by
  rw [testMatrix,testMatrix,testMatrix,p.conv_mul]
  congr 1
  funext x
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp,hq,indicator]

theorem test_idem (P : Word n → Prop) :
    p.testMatrix P * p.testMatrix P = p.testMatrix P := by
  simp [p.test_inter]

theorem test_comm (P Q : Word n → Prop) :
    p.testMatrix P * p.testMatrix Q = p.testMatrix Q * p.testMatrix P := by
  rw [p.test_inter,p.test_inter]
  congr 1
  funext x
  exact propext and_comm

theorem test_rank (P : Word n → Prop) [DecidablePred P] :
    (p.testMatrix P).rank = Fintype.card {x // P x} := by
  rw [testMatrix,p.conv_rank,Fintype.card_subtype,Fintype.card_subtype]
  simp [indicator]

theorem conv_charpoly (f : Table K n) :
    (p.conv f).charpoly = ∏ x, (X - C (f x)) := by
  rw [p.conv_factor, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      p.inverse_forward,one_mul,Matrix.charpoly_diagonal]

theorem test_charpoly (P : Word n → Prop) :
    (p.testMatrix P).charpoly =
      (X-1) ^ Fintype.card {x // P x} * X ^ Fintype.card {x // ¬P x} := by
  rw [testMatrix,p.conv_charpoly]
  simp only [indicator,apply_ite C,map_one,map_zero,sub_ite,sub_zero]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const,Fintype.card_subtype]

variable {m k : ℕ}

/-- Counts the *actual* number of compatible assignments on a closed net.
    Each entry is a finite marked reading, without a chosen legal input. -/
def returnMap (s : Side 0 m) : FM K m :=
  Matrix.of fun a b => p.response s (a-b) (fun _ => 0)

lemma return_test (s : Side 0 m) :
    p.returnMap s = p.testMatrix (s.Proper (fun _ => 0)) := by
  ext a b
  exact (p.test_entry _ a b).symm

theorem return_rank (s : Side 0 m) :
    (p.returnMap s).rank = Fintype.card {x // s.Proper (fun _ => 0) x} := by
  rw [p.return_test,p.test_rank]

theorem return_projector (s : Side 0 m) :
    p.returnMap s * p.returnMap s = p.returnMap s := by
  rw [p.return_test,p.test_idem]

theorem compatibility_rank (s : Side n m) (t : Side n k) :
    (p.testMatrix s.extendsWord * p.testMatrix t.extendsWord).rank =
      Module.finrank K ↥(p.orbit s ⊓ p.orbit t) := by
  rw [p.joint_rank,p.test_inter,p.test_rank]


end Palette
end Xinghan.Boundary
