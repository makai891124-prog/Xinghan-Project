import FifteenCompassAtlas

/-!
给出从三位要求到同图同端口的一份具体输入的总函数。每个报一的位置都接到度零非零性和原网合法标号。
-/
namespace Xinghan.Marked.Compass

open Exchange Pivot Wide

def realize (t : Triple) : Exhibit :=
  if t.1 then
    if t.2.1 then if t.2.2 then sample7 else sample6
    else if t.2.2 then sample5 else sample4
  else if t.2.1 then if t.2.2 then sample3 else sample2
    else if t.2.2 then sample1 else sample0

theorem realize_ok (t : Triple) : Gives (realize t) t := by
  obtain ⟨u,v,w⟩ := t
  cases u <;> cases v <;> cases w
  · exact sample0_ok
  · exact sample1_ok
  · exact sample2_ok
  · exact sample3_ok
  · exact sample4_ok
  · exact sample5_ok
  · exact sample6_ok
  · exact sample7_ok

theorem full_range (t : Triple) : Outcome t := ⟨_,realize_ok t⟩

def selected (z : Exhibit) := readPair (meter z)

theorem select_alt (z : Exhibit) : Alt (selected z) := alt_read _ _ _

theorem select_triple (z : Exhibit) : triple (selected z) = triple (meter z) := by rfl

theorem select_all (t : Triple) : triple (selected (realize t)) = t :=
  (select_triple _).trans (realize_ok t).2

theorem has_mark {z : Exhibit} (q : Prepared z)
    {a b : Nat} (ma : a ∈ threeSeats) (mb : b ∈ threeSeats)
    (hit : selected z a b = true) :
    LiveFilm (blankSeats++threeSeats) z.rows (mark threeSeats a b) ∧
    ∃ f, Proper Sixteen.web f := by
  have ne : a ≠ b := by intro h; subst b; rw [(select_alt z).diag] at hit; contradiction
  have n : (blankSeats++threeSeats).Nodup := by decide
  have u := (checkRows_iff.mp q.2.2.1).2
  have d : degreeZero (blankSeats++threeSeats) z.rows (mark threeSeats a b) := by
    rw [degreeZero,Twig.dots_append,Twig.dots_zero (zeroes n _ _),q.2.2.2]
    have v := mark_total (show threeSeats.Nodup from by decide) ma mb ne
    have size : threeSeats.length = 3 := rfl
    have allsize : (blankSeats++threeSeats).length = 6 := rfl
    omega
  rw [selected,readPair,ite_eq_right ne,meter,light] at hit
  obtain ⟨h,c⟩ := film_certificate n u d q.1 (of_decide_eq_true hit)
  exact ⟨⟨n,u,d,h⟩,c⟩

end Xinghan.Marked.Compass
