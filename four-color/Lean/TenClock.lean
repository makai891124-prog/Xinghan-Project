import TenCycle
import SignCube

/-! 对十时刻循环平移求和，保留整数值与模五余数。 -/

namespace Xinghan.Ten

open Classical
open Xinghan.Shadow (Seat)
variable {U V W : Stamp} {j : Time}

def dial (f : Time → Int) := ((List.finRange 10).map f).sum

theorem dial_one (f : Time → Int) : dial (fun i => f (i+1)) = dial f := by
  let tail : List Time := [1,2,3,4,5,6,7,8,9]
  have shift : ((List.finRange 10).map (fun i : Time => i+1)) = tail ++ [0] := rfl
  have base : List.finRange 10 = 0 :: tail := rfl
  change (((List.finRange 10).map (fun i : Time => i+1)).map f).sum = _
  unfold dial
  rw [shift,base,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  rw [List.map_singleton,List.sum_singleton,Int.add_comm]
  rfl

theorem dial_rotate (f : Time → Int) (j : Time) : dial (fun i => f (j+i)) = dial f := by
  have step (n : Nat) (h : n < 10) : dial (fun i => f ((⟨n,h⟩ : Time)+i)) = dial f := by
    induction n with
    | zero =>
      have eq : ∀ i : Time, (⟨0,h⟩ : Time)+i = i := by
        intro i; apply Fin.ext; simp
      simp only [eq]
    | succ n ih =>
      have lt : n < 10 := by omega
      have eq (i : Time) : (⟨n.succ,h⟩ : Time)+i = (⟨n,lt⟩ : Time)+(i+1) := by
        apply Fin.ext
        simp only [Fin.val_add]
        change (n.succ+i.val)%10 = (n+(i.val+1)%10)%10
        omega
      simp only [eq]
      exact (dial_one (fun i => f ((⟨n,lt⟩ : Time) + i))).trans (ih lt)
  exact step _ j.isLt

noncomputable def mass (U : Stamp) (f : Time → Int) :=
  dial fun i => if U i then f i else 0

theorem mass_rotate (f : Time → Int) (j : Time) :
    mass U f = mass (fun i => U (j+i)) (fun i => f (j+i)) :=
  (dial_rotate (fun i => if U i then f i else 0) j).symm

theorem mass_at (f : Time → Int) {a : Time} (h : ∀ i, U i ↔ i = a) :
    mass U f = f a := by
  unfold mass dial
  rw [SignCube.sum_single (show (List.finRange 10).Nodup by decide) (List.mem_finRange a)]
  · simp [h]
  · intro i _ ne
    simp [h,ne]

theorem mass_or (f : Time → Int) (dis : ∀ i, U i → ¬ V i) :
    mass (fun i => U i ∨ V i) f = mass U f + mass V f := by
  unfold mass dial
  rw [← SignCube.sum_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases a : U i
  · simp [a,dis i a]
  · simp [a]

theorem mass_two (f : Time → Int) {a b : Time} (ne : a ≠ b)
    (h : ∀ i, U i ↔ i = a ∨ i = b) : mass U f = f a + f b := by
  have h' : U = (fun i => i = a ∨ i = b) := funext (fun i => propext (h i))
  rw [h',mass_or (U := fun i => i = a) (V := fun i => i = b) f
    (fun _ p q => ne (p.symm.trans q)),mass_at f (fun _ => Iff.rfl),mass_at f (fun _ => Iff.rfl)]

theorem mass_three (f : Time → Int) {a b d : Time} (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (h : ∀ i, U i ↔ i = a ∨ i = b ∨ i = d) : mass U f = f a + (f b + f d) := by
  have h' : U = (fun i => i = a ∨ i = b ∨ i = d) := funext (fun i => propext (h i))
  rw [h',mass_or (U := fun i => i = a) (V := fun i => i = b ∨ i = d) f
    (fun _ p q => q.elim (fun h => ab (p.symm.trans h)) (fun h => ad (p.symm.trans h))),
    mass_at f (fun _ => Iff.rfl),mass_two f bd (fun _ => Iff.rfl)]

end Xinghan.Ten
