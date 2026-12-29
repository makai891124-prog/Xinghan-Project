import FifteenTurnNine

/-!
同一组方向同时控制费用与还原。每张基表都从相同的坐标架起步，使循环的末窗口能与下一张表共用第一轮。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}
variable {X Y Z : Crowd} {d : Nat}

def pivot : Frame := ⟨.z,false,true,false,false⟩

def baseOne : List Frame := [
    ⟨.z,false,true,false,false⟩,
    ⟨.z,false,true,true,true⟩,
    ⟨.z,false,false,false,true⟩,
    ⟨.b,false,true,false,false⟩,
    ⟨.b,false,true,true,true⟩,
    ⟨.b,false,false,false,true⟩,
    ⟨.a,false,true,false,false⟩,
    ⟨.a,false,true,true,true⟩,
    ⟨.a,false,false,false,true⟩,
    ⟨.z,false,false,true,false⟩,
    ⟨.b,false,false,true,false⟩,
    ⟨.a,false,false,true,false⟩]

def baseTwo : List Frame := [
    ⟨.z,false,true,false,false⟩,
    ⟨.a,true,true,true,false⟩,
    ⟨.a,false,true,false,false⟩,
    ⟨.z,true,true,false,false⟩,
    ⟨.b,true,false,true,false⟩,
    ⟨.z,false,false,true,false⟩,
    ⟨.a,false,false,false,true⟩,
    ⟨.b,false,true,false,false⟩,
    ⟨.b,false,false,true,false⟩,
    ⟨.z,true,false,true,true⟩,
    ⟨.b,true,true,false,true⟩,
    ⟨.b,false,true,true,true⟩,
    ⟨.a,false,false,true,false⟩,
    ⟨.b,false,false,false,true⟩,
    ⟨.a,false,true,true,true⟩,
    ⟨.z,false,false,false,true⟩,
    ⟨.a,true,false,false,true⟩,
    ⟨.z,false,true,true,true⟩]

def baseThree : List Frame := [
    ⟨.z,false,true,false,false⟩,
    ⟨.b,false,true,false,false⟩,
    ⟨.b,false,false,false,true⟩,
    ⟨.z,false,false,false,true⟩,
    ⟨.a,false,false,true,false⟩,
    ⟨.a,false,true,false,false⟩,
    ⟨.a,true,true,true,false⟩,
    ⟨.z,true,true,false,true⟩,
    ⟨.b,true,false,false,false⟩,
    ⟨.b,true,true,true,false⟩,
    ⟨.z,true,true,false,true⟩,
    ⟨.a,false,false,true,false⟩,
    ⟨.a,true,false,true,true⟩,
    ⟨.a,true,true,true,false⟩,
    ⟨.z,true,false,true,true⟩,
    ⟨.b,false,false,true,false⟩,
    ⟨.z,false,true,false,false⟩,
    ⟨.b,true,false,false,false⟩,
    ⟨.b,true,true,true,false⟩,
    ⟨.z,true,true,true,false⟩,
    ⟨.a,true,true,true,false⟩,
    ⟨.a,false,true,false,false⟩,
    ⟨.b,false,false,true,false⟩,
    ⟨.a,true,false,true,true⟩,
    ⟨.z,true,false,true,true⟩,
    ⟨.z,false,false,true,false⟩,
    ⟨.z,false,true,false,false⟩,
    ⟨.a,false,true,false,false⟩,
    ⟨.b,true,true,false,true⟩,
    ⟨.b,false,true,true,true⟩]

def baseFive : List Frame := [
    ⟨.z,false,true,false,false⟩,
    ⟨.b,false,false,false,true⟩,
    ⟨.b,false,true,true,true⟩,
    ⟨.z,false,false,true,false⟩,
    ⟨.a,false,true,true,true⟩,
    ⟨.z,false,true,true,true⟩,
    ⟨.a,true,true,false,true⟩,
    ⟨.z,true,false,false,false⟩,
    ⟨.a,false,false,false,true⟩,
    ⟨.z,true,false,false,false⟩,
    ⟨.b,false,false,true,false⟩,
    ⟨.b,true,false,true,true⟩,
    ⟨.z,false,false,false,true⟩,
    ⟨.a,false,true,true,true⟩,
    ⟨.b,false,true,false,false⟩,
    ⟨.a,true,true,false,true⟩,
    ⟨.z,false,true,true,true⟩,
    ⟨.b,true,true,false,true⟩,
    ⟨.b,true,false,true,true⟩,
    ⟨.z,true,true,false,true⟩,
    ⟨.a,false,true,true,true⟩,
    ⟨.a,false,false,false,true⟩,
    ⟨.b,false,true,false,false⟩,
    ⟨.b,false,false,false,true⟩,
    ⟨.z,true,true,true,false⟩,
    ⟨.z,true,false,false,false⟩,
    ⟨.b,true,true,true,false⟩,
    ⟨.b,true,false,false,false⟩,
    ⟨.a,true,false,false,false⟩,
    ⟨.a,true,true,true,false⟩,
    ⟨.z,false,false,true,false⟩,
    ⟨.z,true,true,false,true⟩,
    ⟨.a,false,true,false,false⟩,
    ⟨.z,false,true,true,true⟩,
    ⟨.b,true,true,false,true⟩,
    ⟨.b,true,false,false,false⟩,
    ⟨.z,true,true,true,false⟩,
    ⟨.a,true,true,false,true⟩,
    ⟨.a,true,false,false,false⟩,
    ⟨.a,false,false,false,true⟩,
    ⟨.b,false,true,false,false⟩,
    ⟨.a,true,false,false,false⟩]

def cycle24 : List Frame := [
    ⟨.z,false,true,false,false⟩,
    ⟨.z,false,false,false,true⟩,
    ⟨.a,true,false,true,true⟩,
    ⟨.a,false,false,false,true⟩,
    ⟨.a,true,true,false,true⟩,
    ⟨.b,true,true,true,false⟩,
    ⟨.b,false,false,false,true⟩,
    ⟨.b,true,false,false,false⟩,
    ⟨.a,false,true,true,true⟩,
    ⟨.a,false,false,true,false⟩,
    ⟨.b,true,true,false,true⟩,
    ⟨.b,false,true,false,false⟩,
    ⟨.b,true,false,true,true⟩,
    ⟨.z,true,false,true,true⟩,
    ⟨.z,false,true,true,true⟩,
    ⟨.z,true,true,false,true⟩,
    ⟨.b,false,false,true,false⟩,
    ⟨.b,false,true,true,true⟩,
    ⟨.z,true,false,false,false⟩,
    ⟨.z,false,false,true,false⟩,
    ⟨.z,true,true,true,false⟩,
    ⟨.a,true,false,false,false⟩,
    ⟨.a,false,true,false,false⟩,
    ⟨.a,true,true,true,false⟩]

def joined (f : List Frame) := canvas (f++[pivot])
def shot (f : List Frame) (n : Nat) := ((joined f).drop n).take 9

theorem inFocus {c : List (List Int)} (h : check L (n:Int) c=true) (v : 0<n) : Reads 0 L := by
  intro X Y a i t
  have g := consequence (certify h) a t
  simp only [Int.natCast_zero,Int.emod_zero] at g
  rw [Nat.mod_zero,Nat.mod_zero]
  exact Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_right (by omega : (n:Int)≠0) g)

end Xinghan.Marked.Listen.Hear.Census.Turn
