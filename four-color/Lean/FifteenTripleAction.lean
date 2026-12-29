import FifteenTripleCut

/-!
在所有真实内边上同步平移或反向。平移由总点数读出，镜像由同一个域元平方读出。
-/
namespace Xinghan.Marked.Triple

open Q Diamond

variable {E : Type} [DecidableEq E] {s t : List E} {f g : List (Star E)} {v : Star E}
variable {d c b : E → P}

/-- Simultaneous shift of every exterior reading. -/
theorem slide (hs : s.Nodup) (f : List (Star E)) (d c : E → P) :
    part s (test f) d (fun e => P.a + c e) =
      exp (charge s d) * part s (test f) d c := by
  symm
  unfold part
  rw [← read_weight s hs,← read_weight s hs (fun u => test f (mix s u (fun e => P.a + c e))) d,
      ← read_scale]
  apply read_cycle s hs
  intro u k h
  have w : mix s k (fun e => P.a+c e) = fun e => P.a + mix s u c e := by
    funext e
    by_cases m : e ∈ s
    · simp [mix,m,h e m]
    simp [mix,m]
  rw [w,test_same (proper_rot _ _),← weight_congr s d h,weight_rot,massoc]

theorem slide_by (hs : s.Nodup) (f : List (Star E)) (d c : E → P) (x : P) :
    part s (test f) d (fun e => x + c e) =
      exp (charge s d * x) * part s (test f) d c := by
  cases x with
  | z => simp only [pz,timesz,exp_zero,one_mul]
  | a => rw [timesa,slide hs]
  | b =>
    have h : P.b = P.a + P.a := rfl
    rw [h,distpr,timesa,exp_add,massoc]
    simp only [assocp,slide hs]

/-- Under reflection the fixed-dot reading is squared. -/
theorem reflect (s : List E) (f : List (Star E)) (d c : E → P) :
    part s (test f) d (fun e => -c e) =
      part s (test f) d c * part s (test f) d c := by
  let u : Row E := fun b => test f (mix s b c)
  have a : (fun b => test f (mix s b (fun e => -c e))) = fun b => u (fun e => -b e) := by
    funext b
    have eq : mix s (fun e => -b e) c = fun e => -mix s b (fun j => -c j) e := by
      funext e
      by_cases m : e ∈ s <;> simp [mix,m,nn]
    simp only [u,eq,test_neg]
  have b : (fun y => u y * u y) = u := by
    funext y
    unfold u test
    split <;> simp
  change read s _ d = read s u d * read s u d
  rw [read_square,a,neg_read,b]

end Xinghan.Marked.Triple
