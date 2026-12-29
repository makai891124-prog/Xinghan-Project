import FifteenTripleSolve
import FifteenDASDistOps

/-!
允许在任意真实边上继续加点时，两段过去在所有后续中等价，当且仅当它们对每份相容的完整记录给出相同的乘法权。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode

variable {E : Type} [DecidableEq E] {s : List E} {f : List (Star E)} {v : Star E}
variable {d c b : E → P}

/-- The observer may return to every real edge, always using the same edge name. -/
def Same (f : List (Star E)) (d b : E → P) :=
  ∀ t : E → P, score f (fun e => d e + t e) = score f (fun e => b e + t e)

def record (s : List E) (f : List (Star E)) (d : E → P) (c : E → P) :=
  weight s d c * test f c

theorem translated (h : s.Nodup) (f : List (Star E)) (d t : E → P) :
    Z s f (fun e => d e + t e) = read s (record s f d) t := by
  rw [Z_join s h,← read_weight s h (record s f d) t]
  apply congrArg (fun r => read s r bare)
  funext u
  rw [record,prodQ (weight s d u),massoc]

theorem same_iff (f : List (Star E)) (d b : E → P) : Same f d b ↔
    ∀ c, Proper f c → weight (names f) d c = weight (names f) b c := by
  let s := names f
  have n : s.Nodup := names_nodup f
  constructor
  · intro h u m
    have eq : ∀ t, read s (fun c => record s f d c + record s f b c) t = 0 := by
      intro t; rw [read_add,add_eq_dark,← translated n,← translated n]
      exact h t
    have a := read_separates s n _ eq u
    have same (e : E) (k : e ∈ s) : mask s u e = u e := by simp [mask,k]
    have pass : Proper f (mask s u) :=
      proper_agrees (names_cover f) (fun x i => (same x i).symm) m
    rw [add_eq_dark,record,record,test_ok _ _ pass,mul1,mul1,
      weight_congr s d same,weight_congr s b same] at a
    exact a
  intro h t
  have a : record s f d = record s f b := test_ext f (weight s d) (weight s b) h
  change Z s f (fun e => d e + t e) = Z s f (fun e => b e + t e)
  rw [translated n,translated n,a]

theorem shift (h : Same f d b) (t : E → P) :
    Same f (fun e => d e + t e) (fun e => b e + t e) := by
  intro u
  simp only [assocp]
  exact h _

end Xinghan.Marked.Listen
