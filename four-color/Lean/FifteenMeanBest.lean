import FifteenMeanLine

/-!
第 2 组的 81 种可辨记忆各经历一次，每问一份新副本并且只添一点。见亮、还原单点答卷、兼顾两者的最少总新点数分别为 143、399、405。
-/
namespace Xinghan.Marked.Listen.Hear.Mean

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}

def bill (s : Physical) := all fun x =>
  if x.total=P.b then (outlay s (fill x) : Int) else 0

theorem same_fee (i : Single s) : bill s=total s := by
  simp only [bill,total,length_bill i]; rfl

def Minimum (goal : Physical → Prop) (n : Int) :=
  (∃ s,Single s ∧ goal s ∧ bill s=n) ∧
    (∀ s,Single s → goal s → n≤bill s)

theorem three_prices :
    Minimum Wins 143 ∧ Minimum Relays 399 ∧ Minimum (fun s => Wins s ∧ Relays s) 405 := by
  have i := fastest.1
  refine ⟨⟨⟨find,i,hit,(same_fee i).trans hit_count⟩,?_⟩,
    ⟨⟨shortRun,relay_one,relayed,(same_fee relay_one).trans saved_six⟩,?_⟩,
    ⟨⟨fivePlan,points,⟨lit,told⟩,(same_fee points).trans fits_both.2.2.2⟩,?_⟩⟩
  · intro s a h; rw [same_fee a];exact hunt_min a h
  · intro s a h; rw [same_fee a];exact relay_min a h
  intro s a h;rw [same_fee a];exact both_min a h.2 h.1

theorem five_everywhere (i : Single s) (j : Relays s) (w : Wins s) (u : Second d) :
    5≤(execute d s).length := by
  apply Nat.le_of_not_gt
  intro a
  exact short_dark i j u (by omega) (w d u)

end Xinghan.Marked.Listen.Hear.Mean
