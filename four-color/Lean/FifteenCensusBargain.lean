import FifteenCensusCross

/-!
在 81 份各一次的基准下，若保证见亮的一轮还花不到 149 问，前两问一定将人群压到少于二十。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces Q Tree Mean
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}
variable {t : Border} {x y : State}

def price (l : List Border) := Mean.total (Prior.halt l)
def proper (P : List (List Border)) := ∀ l∈P,Connected l

theorem floor (a : Connected l) : 143≤price l :=
  Mean.hunt_min (Mean.one_per_stop (Prior.all_one _)) (Prior.wins_halt a)

theorem scarce (u : Connected (e::t::l)) (h : price (e::t::l)<149) :
    score (label e) (label t)<20 := by
  have j := Faces.five u
  match l with
  | [] | [_] => simp at j
  | f::g::L =>
    let V := Faces.along [e,t,f]
    have w := next_two (U:=V) (by rfl) (Prior.all_one _) (face_question g).1
    have d := Mean.cost_min (Prior.wins_halt u)
    have k := Mean.after_two (face_question e).1 (face_question t).1
    rw [(face_question e).2,(face_question t).2] at k
    simp only [Mean.fiveSum,Mean.before,Prior.halt,history,Faces.along,List.map_cons,
      List.take_succ_cons,List.take_zero,Mean.beginning,Mean.after_one (face_question e).1,k] at d
    simp only [V,Faces.along,List.map_cons,List.map_nil,List.cons_append,List.nil_append] at w
    unfold price Prior.halt Faces.along at h
    simp only [List.map_cons] at h
    unfold score
    omega

end Xinghan.Marked.Listen.Hear.Census
