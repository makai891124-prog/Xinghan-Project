import FifteenTurnGroups

/-!
任意五问有效路线的带权下界。若前两问代价小，必是同方向只变一个端点，于是第二问仍留三个单面和一条双路。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}

def Spread (l : Path) := singles (steps l)-chains (steps l)
def tilt (l : Path) := singleCount l-chainCount l

theorem spread_eq (l : Path) : Spread l =
    tilt (l.take 1)+tilt (l.take 2)+tilt (l.take 3)+tilt (l.take 4) := by
  simp only [Spread,tilt,singleCount,chainCount,singles,chains,steps]
  omega

theorem small_start (w : score (label e) (label t)<20) :
    singleCount [e,t]=3 ∧ chainCount [e,t]=1 := by
  have axisEq := (near w).1
  have h := pass w (F:=faceAt 10) (by intro j;cases j <;> rfl)
  rw [on_opp (by intro j; cases j <;> rfl : Opp (faceAt 10)),
    on_opp (by intro j; cases j <;> rfl : Opp (faceAt 10)),axisEq] at h
  obtain ⟨r,x,y⟩ := e
  obtain ⟨s,u,v⟩ := t
  change r=s at axisEq
  subst s
  have d : (x ^^ y)≠(u ^^ v) := fun k => h (congrArg (fun z => across (faceAt 10) r ^^ z) k)
  have g : (u=(!x) ∧ v=y) ∨ (u=x ∧ v=(!y)) := by
    revert d
    cases x <;> cases y <;> cases u <;> cases v <;> decide
  rcases g with ⟨f,z⟩|⟨f,z⟩ <;> subst u <;> subst v <;>
    cases r <;> cases x <;> cases y <;> exact ⟨rfl,rfl⟩

theorem immediate (e : Border) : tilt [e]=2 := by
  rw [tilt,(first_line e).1,(first_line e).2];rfl

theorem modest (e : Border) (l : Path) : -2≤tilt (e::l) := by
  have h : chainCount (e::l)≤chainCount [e] := decreasing [e] l
  have := (first_line e).2
  have := no_negative (e::l)
  unfold tilt
  omega

theorem three_more (w : score (label e) (label t)<20) (a b : Border) :
    3≤tilt [e]+tilt [e,t]+tilt [e,t,a]+tilt [e,t,a,b] := by
  obtain ⟨s,k⟩ := small_start w
  have h : singleCount [e,t]-2≤singleCount [e,t,a] := lose_two [e,t] a
  have p : chainCount [e,t,a]≤chainCount [e,t] := decreasing [e,t] [a]
  have q : chainCount [e,t,a,b]≤chainCount [e,t] := decreasing [e,t] [a,b]
  have := no_negative [e,t,a,b]
  rw [immediate]
  unfold tilt
  omega

theorem anchor (u : Good l) : 861≤6*price l+Spread l := by
  have h := u.1
  have j := Census.floor u.2
  match l with
  | [e,t,a,b,c] =>
    rw [spread_eq]
    change 861≤6*price [e,t,a,b,c]+(tilt [e]+tilt [e,t]+tilt [e,t,a]+tilt [e,t,a,b])
    by_cases k : price [e,t,a,b,c]<149
    · have := three_more (scarce u.2 k) a b
      omega
    have := immediate e
    have d : -2≤tilt [e,t] := modest e [t]
    have g : -2≤tilt [e,t,a] := modest e [t,a]
    have m : -2≤tilt [e,t,a,b] := modest e [t,a,b]
    omega
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at h

end Xinghan.Marked.Listen.Hear.Census.Turn
