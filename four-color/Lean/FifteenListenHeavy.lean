import FifteenListenWire

/-!
每组都至少八条独立信息。只保留高费用问题，再补入廉价问题的公共读数，剩下的问题仍能区分 256 个向量。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode Diamond

variable {c d b : Nat → P} {i j k r : P}
variable {x y : State}
open DASFoundations

def rich (n : Nat) (ts : List Probe) := ts.filter (fun u => decide (fee u≠n))

theorem expensive {ts : List Probe} (p : scheme ts) (r : P) (n : Nat) (l : List Probe)
    (a : ∀ v w, (∀ t ∈ l,ray v t=ray w t) → cheap v w n) :
    8 ≤ l.length + (rich n (subset r ts)).length := by
  rw [← List.length_append]
  apply strength
  intro v w h
  apply extended p r
  intro u m
  by_cases e : fee u=n
  · exact a v w (fun t t' => h t (List.mem_append_left _ t')) u e
  exact h _ (List.mem_append_right _ (by simp [rich,m,e]))

theorem heavy {ts : List Probe} (p : scheme ts) :
    7 ≤ (rich 0 (subset .z ts)).length ∧ 3 ≤ (rich 1 (subset .b ts)).length := by
  have a := expensive p .z 0 [stick bare] (fun _ _ h => free (h _ List.mem_cons_self))
  have b := expensive p .b 1 start (fun _ _ h => unit h)
  simp only [start,List.length_cons,List.length_nil] at a b
  omega

theorem expense (l : List Probe) (n : Nat) (h : ∀ u ∈ l, fee u%3=n) :
    n*l.length+3*(rich n l).length≤paid l := by
  induction l with
  | nil => simp [rich,paid]
  | cons u us ih =>
    have a := h u List.mem_cons_self
    have t := ih (fun i s => h i (List.mem_cons_of_mem _ s))
    have e : rich n (u::us)=if fee u≠n then u::rich n us else rich n us := by
      simp [rich,List.filter_cons]
    have y : paid (u::us)=fee u+paid us := by simp [paid]
    rw [e,y,List.length_cons,Nat.mul_add,Nat.mul_one]
    split <;> try rw [List.length_cons]
    all_goals omega

end Xinghan.Marked.Listen
