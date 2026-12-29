import FifteenTurnSnapshot

/-!
把三面恒等式乘人数并相加。保存所有十五对的同号人数就能在整数或奇数模数下推出第二问。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}
variable {X Y Z : Crowd} {d : Nat}

def meets (s : Frame) (X : Crowd) (n : Nat) := tally X (dark ((chart s).take 2)) n

theorem combine_line (s : Frame) (X : Crowd) (n : Nat) :
    2*meets s X n+tally X (dark []) n =
      tally X (dark ((chart s).take 1)) n+tally X (dark (dual (chart s))) n+
      tally X (outer s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have b := corners s n
    simp only [formula] at b
    unfold meets at *
    rw [tally,tally,tally,tally,tally]
    have q (x : Bool) : (if x then X n else 0)=x.toNat*X n := by cases x <;> simp
    simp only [q,show dark [] n=true by rfl,ite_true]
    have m := congrArg (fun k => k*X n) b
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at m
    omega

theorem base_pair (e : Border) : dark [e]∈basis22 := by
  have u : loc e<12 ∧ rim (loc e)=e := by
    obtain ⟨r,s,t⟩ := e
    cases r <;> cases s <;> cases t <;> decide
  exact List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_map.mpr ⟨loc e,List.mem_range.mpr u.1,by rw [u.2]⟩)))

theorem belongs (s : Frame) :
    dark ((chart s).take 1)∈basis22 ∧ dark (dual (chart s))∈basis22 := by
  obtain ⟨p,r,u,v,w⟩ := s
  cases r <;> simp only [chart,dual,List.take_succ_cons,List.take_zero,
    List.drop_succ_cons,List.drop_zero,ite_true,ite_false,Bool.false_eq_true] <;>
    exact ⟨base_pair _,base_pair _⟩

def shown (d : Nat) (X Y : Crowd) :=
   ∀ q∈basis22,tally X q 31%d=tally Y q 31%d

theorem second_line (c : d=0 ∨ d%2=1) (s : Frame)
    (v : shown d X Y) : left X ((chart s).take 2)%d=left Y ((chart s).take 2)%d := by
  have w := v (dark []) List.mem_cons_self
  have e := v _ (belongs s).1
  have h := v _ (belongs s).2
  have z := v _ (fits_outer s)
  have t : (2*meets s X 31+tally X (dark []) 31)%d=
      (2*meets s Y 31+tally Y (dark []) 31)%d := by
    rw [combine_line,combine_line,Nat.add_mod,z,Nat.add_mod (_+_ : Nat) (tally Y (outer s) 31)]
    rw [Nat.add_mod _ (tally X (dark (dual _)) 31),e,h,
      Nat.add_mod (tally Y (dark ((chart s).take 1)) 31) (tally Y (dark (dual _)) 31)]
  rw [← Nat.add_mod_mod,w,Nat.add_mod_mod,cancel_right] at t
  rcases c with rfl|p
  · rw [Nat.mod_zero,Nat.mod_zero] at t ⊢
    exact Nat.mul_left_cancel (by decide : 0<2) t
  apply double_mod (by omega) p
  rw [Nat.mul_comm _ 2,Nat.mul_comm _ 2]
  exact t

end Xinghan.Marked.Listen.Hear.Census.Turn
