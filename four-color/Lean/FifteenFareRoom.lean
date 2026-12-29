import FifteenFareWeight

/-!
在第 2 组中，每次贵题要比普通题多花至少三点。若费用不足 n+3m，那么每条用了至少 m 次贵题的路线应占两个末端位置。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}
variable {m : Nat}

theorem weighted (e : exact g s) (u : Stratum .b g)
    (d : depth s≤n) (w : worst fee s<n+3*m) :
    cards g + cards (twice g s m) ≤ (2:Int)^n := by
  induction n generalizing s g m with
  | zero =>
    cases s with
    | fork p k => simp [depth] at d
    | stop =>
      have f : 0<m := by omega
      have q : twice g stop m=(fun _ => false) := by
        funext x
        simp [twice,expensive,show ¬m≤0 by omega]
      have h : cards (fun _ => false)=0 := rfl
      rw [q,h,Int.add_zero]
      exact room e d
  | succ n ih =>
    cases s with
    | stop =>
      have f := room e (show depth (α:=Probe) stop ≤ n from Nat.zero_le _)
      have h := bonus g stop m
      rw [Int.pow_succ]
      omega
    | fork p k =>
      rw [depth] at d
      rw [worst] at w
      rw [Int.pow_succ]
      by_cases a : fee p=0
      · have f := room (n:=n) (quiet e u a) (by omega)
        have h := bonus g (fork p k) m
        omega
      have h := discount a
      have l := ih (m:=m-bump p) (less e false) (stripe u _ _) (by omega) (by omega)
      have r := ih (m:=m-bump p) (less e true) (stripe u _ _) (by omega) (by omega)
      rw [divided g (shape p),divided (twice g _ _) (shape p),split_weight,split_weight]
      omega

theorem scarce (e : exact g s) (u : Stratum .b g) (d : depth s≤4)
    (w : worst fee s<4+3*m) (h : 14≤cards g) : cards (twice g s m) ≤ 2 := by
  have f := weighted e u d w
  have i : (2:Int)^4=16 := rfl
  omega

end Xinghan.Marked.Listen.Hear.Fee
