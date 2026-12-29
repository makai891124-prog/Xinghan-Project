import FifteenTurnProbe

/-!
基准费用取等且最后才亮，恰有一对相对面异号。前三问至少留下五人，第四问最多留下两人。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}

theorem last_population (h : Connected (e::t::a::b::l))
    (w : price (e::t::a::b::l)=143) :
    cards (remain [e,t,a,b])≤2 := by
  have v := Mean.cost_min (Prior.wins_halt h)
  have f := Mean.at_two (face_question e).1 (face_question t).1
  have g := Mean.at_three e t a
  rw [← dim_face] at g ⊢
  simp only [price,Prior.halt,Faces.along,List.map_cons,List.map_nil] at w g ⊢
  simp only [fiveSum,before,Prior.halt,history,Faces.along,List.map_cons,List.take_succ_cons,
    List.take_zero,beginning,after_one (face_question e).1] at v
  omega

theorem counts {F : Paint} (k : Silent F l) : cards (people F)≤cards (remain l) := by
  apply all_step
  intro x
  change yes (people F x)≤yes (remain l x)
  cases t : people F x
  · cases remain l x <;> decide
  rw [behind k x t];exact Int.le_refl _

theorem single_axis {F : Paint} (h : ¬Plain F) (w : cards (people F)≤2) :
    (mixed F .z).toNat+(mixed F .b).toNat+(mixed F .a).toNat=1 := by
  have v {i j k : P} (r : Fee.Flip i j k)
      (x : mixed F i=true) (y : mixed F j=true) : False := by
    have u := count_two r x y
    split at u <;> omega
  cases p : mixed F .z <;> cases q : mixed F .b <;> cases r : mixed F .a <;> first
    | rfl
    | exact (v (Faces.orbit .z) p q).elim
    | exact (v (Faces.orbit .b) q r).elim
    | exact (v (Faces.orbit .a) r p).elim
    | exact (h (by intro j; cases j <;> assumption)).elim

theorem last_mask (v : i<31) (h : Good l) (d : price l=143) (z : steps l i=5) :
    oneDiff i=1 := by
  have m := advance i (l.take 1)
  have n := advance i (l.take 2)
  have k := advance i (l.take 3)
  have f : Silent (faceAt i) (l.take 4) := by
    apply dark_iff.mp
    unfold steps dotRow at z
    unfold dotRow at m n k
    cases b : dark (l.take 4) i <;> first | rfl | rw [b] at z; simp at z; omega
  have u := h.1
  match l with
  | [a,b,c,e,t] =>
    have r : Silent (faceAt i) [a,b,c,e] := f
    have y : ¬Constant (faceAt i) := by
      obtain ⟨x,p,q⟩ := Census.actual v
      rw [← q]
      exact (detected _).mp ⟨x,displays p⟩
    have b' : Prior.CanSave (faceAt i) := ⟨[a,b,c,e],t,rfl,r,h.2⟩
    exact single_axis ((Prior.ready y).mp (Prior.needed b'))
      (Int.le_trans (counts r) (last_population h.2 d))
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at u

end Xinghan.Marked.Listen.Hear.Census.Turn
