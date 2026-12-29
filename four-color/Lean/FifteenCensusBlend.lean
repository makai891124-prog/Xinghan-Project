import FifteenCensusNine

/-!
用一行任意整数对匿名读数加权相加。先加权再合并人群，等于先合并再加权。等余也保留。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}
variable {X Y : Crowd} {p q : Nat → Bool}
variable {c : List Int} {r s : List Border → Int} {w z : Int}

abbrev Reading := List Border → Int

def blend : List Int → List (List Border) → Reading → Int
  | [],_,_ => 0
  | _,[],_ => 0
  | c::cs,t::ts,f => c*f t + blend cs ts f

def dotRow (i : Nat) (l : List Border) : Int := (dark l i).toNat
def report (X : Crowd) (n : Nat) (l : List Border) : Int := tally X (dark l) n

theorem rec_step (X : Crowd) (n : Nat) :
    report X (n+1)=fun l => report X n l+(X n:Int)*dotRow n l := by
  funext t
  rw [report,tally,Int.natCast_add,report,dotRow]
  cases dark t n <;> simp

theorem linear (c : List Int) (P : List (List Border)) (r s : Reading) (z : Int) :
    blend c P (fun l => r l+z*s l)=blend c P r+z*blend c P s := by
  induction c generalizing P with
  | nil => simp [blend]
  | cons b c ih =>
    cases P with
    | nil => simp [blend]
    | cons t P =>
      rw [blend,blend,blend,ih,Int.mul_add,Int.mul_add,Int.mul_left_comm b z]
      omega

theorem origin (X : Crowd) (c : List Int) (P : List (List Border)) :
    blend c P (report X 0)=0 := by
  induction c generalizing P with
  | nil => rfl
  | cons b c ih =>
    cases P with
    | nil => rfl
    | cons t P =>
      rw [blend,ih,show report X 0 t=0 by rfl,Int.mul_zero,Int.zero_add]

theorem combine (u : same d P X Y) (c : List Int) :
    blend c P (report X 31)%(d:Int)=blend c P (report Y 31)%(d:Int) := by
  induction c generalizing P with
  | nil => rfl
  | cons b c ih =>
    cases P with
    | nil => rfl
    | cons t P =>
      have s := ih (P:=P) (fun l a => u l (List.mem_cons_of_mem _ a))
      have a : report X 31 t%(d:Int)=report Y 31 t%(d:Int) := by
        have w := congrArg (fun x : Nat => (x:Int)) (u t List.mem_cons_self)
        simp only [Int.natCast_emod] at w
        exact w
      rw [blend,blend,Int.add_emod _ _ (d:Int),Int.add_emod (b*report Y 31 t),s,
        Int.mul_emod b (report X 31 t),Int.mul_emod b (report Y 31 t),a]

end Xinghan.Marked.Listen.Hear.Census
