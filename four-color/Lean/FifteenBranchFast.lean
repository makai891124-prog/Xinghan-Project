import FifteenBranchAdvance

/-!
实际运行入口 fast。任意输入上与参考算法返回同一份原始标记，包括平手时所作的选择。
灵活切换同一张图上顶点的处理顺序会影响开销。最小费用由全图决定。
-/
namespace Xinghan.Marked.Branch

open Q

variable {E : Type} [DecidableEq E] {p q : List (Op E)} {x : E} {v : Star E}
  {d b : E → P} {f : Row E → Q} {ρ : Row E}

def stream (s : List E) (rs : List (Card E)) : List (Op E) → List (Card E)
  | [] => rs
  | a :: q => stream (move a s) (advance s a rs) q

theorem exact_stream (u : (closed (p++q)).Nodup) (tags : List (E → P)) :
    stream (front p) (tags.map (candidate p)) q =
      (walk p tags q).map (candidate (p++q)) := by
  induction q generalizing p tags with
  | nil => rw [walk,stream,List.append_nil]
  | cons a q ih =>
    have u' : (closed ((p++[a])++q)).Nodup := by simpa using u
    have n : (closed (p++[a])).Nodup := by
      rw [closed_append] at u'
      exact (List.nodup_append.mp u').1
    have e : front (p++[a]) = move a (front p) := move_cut _ _ _
    rw [stream,advance_eq n,← e,ih u',walk,List.append_assoc,List.singleton_append]

def launch (fs : List (Star E)) :=
  stream [] [⟨bare,0,start⟩] (order fs)

theorem exact_launch (fs : List (Star E)) :
    launch fs = (survivors fs).map (candidate (order fs)) := by
  have u : (closed (order fs)).Nodup := by rw [(schedule fs).2.2]; exact names_nodup _
  exact exact_stream (p := []) (q := order fs) u [bare]

def fast (fs : List (Star E)) : Option (E → P) :=
  (pivot bare (launch fs)).map Entry.tag

theorem agrees (fs : List (Star E)) : fast fs = solve fs := by
  rw [fast,exact_launch]
  rfl

theorem optimal {fs : List (Star E)} (h : fast fs = some d) : Cheapest fs d :=
  cheapest ((agrees fs).symm.trans h)

theorem all_zero {fs : List (Star E)} (h : fast fs = none) (d : E → P) : score fs d = 0 :=
  fail ((agrees fs).symm.trans h) d

theorem fast_iff (fs : List (Star E)) :
    (∃ d, fast fs = some d ∧ Cheapest fs d) ↔ ∃ c, Proper fs c := by
  rw [agrees,solves_exactly]

end Xinghan.Marked.Branch
