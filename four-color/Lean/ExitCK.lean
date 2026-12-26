import SweepCK
import IncidenceCK

/-!
# 阻挡持久存在，但每一帧都有短出口
用真正的 Kempe 分量交换计步，补中心本身不计入。
-/

namespace Xinghan.Corona

open Xinghan.Kempe (Link Two Walk switchAt)

/-- 允许任意选择下一次换的颜色和起点。给出一条见证即可。 -/
inductive CanExit : Nat → (V → Color) → Prop
  | done {c : V → Color} {a : Color}
      (ok : Kempe.Proper (Kempe.adjoin E rim) (Kempe.insertColor c a)) : CanExit 0 c
  | step {c : V → Color} {n : Nat} (a b : Color) (i : V)
      (tail : CanExit n (switchAt E c a b i)) : CanExit (n+1) c

theorem CanExit.spin {n : Nat} {c : V → Color} (h : CanExit n c) :
    CanExit n (c ∘ inv) := by
  induction h with
  | @done c a ok =>
    obtain ⟨p,m⟩ := Kempe.insert_iff.mp ok
    apply CanExit.done (a := a)
    apply Kempe.insert_iff.mpr
    constructor
    · intro i j e
      have h := (rot_edge (inv i) (inv j)).mp (by rwa [rot_inv,rot_inv])
      exact p h
    · intro i hi
      exact m _ ((rot_rim (inv i)).mp (by rwa [rot_inv]))
  | step a b i _ ih =>
    apply CanExit.step a b (rot i)
    rw [spin_switch]
    exact ih

theorem short_one : CanExit 2 f1.c := by
  apply CanExit.step (true,false) (true,true) 6
  apply CanExit.step (false,false) (true,true) 2
  change CanExit 0 (switchAt E (switchAt E stage1 _ _ _) _ _ _)
  rw [inside_move,inside_finish]
  exact .done inside_filled

theorem before_step {z : Frame} {n : Nat} (h : CanExit n (advance z).c) :
    CanExit (n+1) z.c :=
  .step _ _ _ h

theorem short_zero : CanExit 3 f0.c :=
  before_step (by rw [update0]; exact short_one)

/-- 第三个时刻也有一个不碰五圈的内部交换。 -/
def hidden3 (i : V) : Color :=
  if i ∈ ([7,12,13,14,10] : List V) then
    Kempe.flip (true,false) (true,true) (stage3 i)
  else stage3 i

def leave3 (i : V) : Color :=
  if i = 2 then (true,false) else hidden3 i

theorem hidden3_same : ∀ i, rim i → hidden3 i = stage3 i := by decide

theorem third_inside : switchAt E stage3 (true,false) (true,true) 7 = hidden3 := by
  apply exact_move _ _ _ _ [12,13,14,10]
  all_goals decide

theorem third_finish : switchAt E hidden3 (false,false) (true,false) 2 = leave3 := by
  apply exact_move _ _ _ _ []
  all_goals decide

theorem short_three : CanExit 2 f3.c := by
  apply CanExit.step (true,false) (true,true) 7
  apply CanExit.step (false,false) (true,false) 2
  change CanExit 0 (switchAt E (switchAt E stage3 _ _ _) _ _ _)
  rw [third_inside,third_finish]
  apply CanExit.done (a := (false,false))
  apply Kempe.insert_iff.mpr
  constructor
  · apply proper_of_darts
    decide
  · unfold Kempe.Missing
    decide

theorem short_two : CanExit 3 f2.c :=
  before_step (by rw [update2]; exact short_three)

theorem always_exit (n : Nat) : ∃ k ≤ 3, CanExit k (trace n).c := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [at_zero]; exact ⟨3,by omega,short_zero⟩
    | 1 => rw [at_one]; exact ⟨2,by omega,short_one⟩
    | 2 => rw [at_two]; exact ⟨3,by omega,short_two⟩
    | 3 => rw [at_three]; exact ⟨2,by omega,short_three⟩
    | m+4 =>
      obtain ⟨k,le,leave⟩ := ih m (by omega)
      rw [rotate_four]
      exact ⟨k,le,leave.spin⟩

theorem loop_with_exits (n : Nat) :
    Kempe.Proper E (trace n).c ∧ Cuts.Six E rim (trace n).c ∧
    ¬ Kempe.CanFree E (trace n).c rim ∧ trace (n+20) = trace n ∧
    (sweep n).Pairwise Divert ∧ (∃ k ≤ 3, CanExit k (trace n).c) :=
  ⟨proper n,six_forever n,no_immediate n,periodic n,sweep_all n,always_exit n⟩

end Xinghan.Corona
