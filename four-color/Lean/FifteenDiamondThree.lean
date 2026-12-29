import FifteenDiamondFlat

/-!
端口全相同时只有三个分支。它们对应同一张真实图里的三份共同值，
用与全部标记相同的总指数对三个非零域元读一次。
-/
namespace Xinghan.Marked.Diamond

open Q Side

variable {i j k n r : Nat} {b c d : Edge → P} {t x y : P}

def piece (n : Nat) (d : Edge → P) (x : P) : Row Edge :=
  fun c => exp (charge (bulk n) d * x) * common n x c

theorem match_piece (t : Clean n d) (_a : k<n) (u : c (k,port)=x) :
    piece n d x c = value k n d c := by
  unfold piece
  by_cases h : Flat k n c
  · rw [uniform t h,match_all (fun i b => (h i b).trans u),mul1,u]
  have z : common n x c = 0 := by
    apply Classical.byContradiction
    intro e
    exact h (fun i m => (pinned e i m).trans u.symm)
  rw [z,mul0]
  exact (Classical.byContradiction fun v => h (succeeds v).2).symm

theorem other_piece (d : Edge → P) (a : k<n) (u : c (k,port)≠x) :
    piece n d x c = 0 := by rw [piece,pinned_off a u,mul0]

theorem three_columns (t : Clean n d) (a : k<n) :
    value k n d = fun c => piece n d .z c + piece n d .a c + piece n d .b c := by
  funext c
  cases h : c (k,port) with
  | z => rw [match_piece t a h,other_piece d a (by rw [h]; decide : c (k,port)≠.a),
      other_piece d a (by rw [h]; decide : c (k,port)≠.b),add0,add0]
  | a => rw [match_piece t a h,other_piece d a (by rw [h]; decide : c (k,port)≠.z),
      other_piece d a (by rw [h]; decide : c (k,port)≠.b),zero_add,add0]
  | b => rw [match_piece t a h,other_piece d a (by rw [h]; decide : c (k,port)≠.z),
      other_piece d a (by rw [h]; decide : c (k,port)≠.a),zero_add,zero_add]

theorem pure (s : List Edge) (d : Edge → P) (x : P) :
    weight s d (fun _ => x) = exp (charge s d * x) := by
  induction s with
  | nil => rfl
  | cons e s ih => rw [weight,ih,charge,distp,exp_add]

theorem piece_read (n : Nat) (d : Edge → P) (x : P) :
    read (ports n) (piece n d x) d = exp (charge (roster n) d * x) := by
  unfold piece common
  rw [read_scale,hit_weight (ports_nd _),pure,roster,charge_append,distp,exp_add]

end Xinghan.Marked.Diamond
