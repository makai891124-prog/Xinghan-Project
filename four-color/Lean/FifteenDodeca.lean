import FifteenFilm

/-!
十二面体的一份四圆盘证书。只在此例计算五个线性因子的一个系数。
下面的边编号与 marked/foam.py 完全一致。圆盘顺序对应边 8、7、26、22。
-/

namespace Xinghan.Marked

inductive Disk where
  | A | B | C | D
  deriving DecidableEq,Repr
open Disk

def dodecaNet : List (Star Nat) :=
  [(0,10,9), (0,11,1), (1,2,12), (2,13,3), (3,4,14),
   (4,15,5), (5,6,16), (6,17,7), (7,8,18), (8,19,9),
   (28,10,20), (29,21,11), (20,12,22), (21,23,13), (22,14,24),
   (23,25,15), (24,16,26), (25,27,17), (18,28,26), (19,27,29)]

def dodecaLabel : Nat → List Disk
  | 0 => [B,D]
  | 1 => [D]
  | 2 => [A,B,C,D]
  | 3 => [B,C,D]
  | 4 => [A]
  | 5 => [B]
  | 6 => [A]
  | 7 => [B]
  | 8 => [A]
  | 9 => [B]
  | 10 => [D]
  | 11 => [B]
  | 12 => [A,B,C]
  | 13 => [A]
  | 14 => [A,B,C,D]
  | 15 => [A,B]
  | 16 => [A,B]
  | 17 => [A,B]
  | 18 => [A,B]
  | 19 => [A,B]
  | 20 => [A,B,C,D]
  | 21 => [A,B]
  | 22 => [D]
  | 23 => [B]
  | 24 => [A,B,C]
  | 25 => [A]
  | 26 => [C]
  | 27 => [B]
  | 28 => [A,B,C]
  | 29 => [A]
  | _ => []

def fourCups := [A,B,C,D]
def fiveRows := [[A,B],[A,B,C],[A,B,C,D],[B,C,D],[B,D]]
def threeDots : Disk → Nat
  | C => 0
  | _ => 1

theorem dodeca_fit : fits dodecaNet dodecaLabel fiveRows = true := by decide

theorem dodeca_grade : degreeZero fourCups fiveRows threeDots := rfl

theorem dodeca_valid : used fourCups fiveRows := by
  intro l h i _
  cases i <;> decide

theorem dodeca_coefficient : coefficient fourCups fiveRows threeDots = 1 := by rfl

theorem dodeca_certificate : doubled fourCups fiveRows threeDots = 1 ∧
    ∃ c, Proper dodecaNet c :=
  film_certificate (by decide) dodeca_valid dodeca_grade dodeca_fit dodeca_coefficient

theorem dodeca_solution : ∃ d, construct dodecaNet = some d ∧ score dodecaNet d = 1 := by
  obtain ⟨d,t⟩ := (construct_iff dodecaNet).mpr dodeca_certificate.2
  exact ⟨d,t,construct_ok _ t⟩

/-- Moving the dot from the first disk to the third changes the answer. -/
def shiftedDots : Disk → Nat
  | A => 0
  | _ => 1

theorem dodeca_shifted : doubled fourCups fiveRows shiftedDots = 0 := by
  rw [closed_coefficient _ (by decide) _ dodeca_valid _ (by rfl)]
  rfl

end Xinghan.Marked
