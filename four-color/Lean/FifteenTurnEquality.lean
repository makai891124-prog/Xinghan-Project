import FifteenTurnValue

/-!
不限定为同一问序的旋转。六个方向的下界同时取等，迫使每一条实际使用的五问路线都有相同的两组总问数。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}

def faceCost (L : Cycle) :=
  6*bill L+singles (due L)-chains (due L)

def Equalized (L : Cycle) :=
    bill L=143*span L ∧
    singles (due L)=14*span L ∧
    chains (due L)=11*span L

theorem profile (u : Good l) (r : 6*price l+Spread l=861) :
    price l=143 ∧ singles (steps l)=14 ∧ chains (steps l)=11 := by
  have h := u.1
  have j := Census.floor u.2
  match l with
  | [e,t,a,b,c] =>
    have s := r
    rw [spread_eq] at r
    change 6*price [e,t,a,b,c]+(tilt [e]+tilt [e,t]+tilt [e,t,a]+tilt [e,t,a,b])=861 at r
    have k : price [e,t,a,b,c]<149 := by
      have := immediate e
      have d : -2≤tilt [e,t] := modest e [t]
      have g : -2≤tilt [e,t,a] := modest e [t,a]
      have m : -2≤tilt [e,t,a,b] := modest e [t,a,b]
      omega
    have v := scarce u.2 k
    have := three_more v a b
    have cost : price [e,t,a,b,c]=143 := by omega
    have z : chains (steps [e,t,a,b,c])=6+chainCount [e]+chainCount [e,t]+
        chainCount [e,t,a]+chainCount [e,t,a,b] := by
      simp only [steps,chains,chainCount,List.take_succ_cons,List.take_zero]
      omega
    have small := (small_start v).2
    have p : chainCount [e,t,a]≤chainCount [e,t] := decreasing [e,t] [a]
    have q : chainCount [e,t,a,b]≤chainCount [e,t] := decreasing [e,t] [a,b]
    have f : singleCount [e,t]-2≤singleCount [e,t,a] := lose_two [e,t] a
    have := no_negative [e,t,a,b]
    have := (small_start v).1
    have := first_line e
    unfold tilt at r
    unfold Spread at s
    exact ⟨cost,by omega,by omega⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at h

theorem splits (l : Path) (L : Cycle) :
    faceCost (l::L)=6*price l+Spread l+faceCost L := by
  rw [faceCost,faceCost,new_bill]
  simp only [Spread,singles,chains,due,List.map_cons,List.sum_cons]
  omega

theorem sum_rigid (w : Valid L) (v : faceCost L≤861*span L) : Equalized L := by
  induction L with
  | nil => unfold Equalized;decide
  | cons l L ih =>
    have parent := w l List.mem_cons_self
    have rest : Valid L := fun _ a => w _ (List.mem_cons_of_mem _ a)
    have := anchor parent
    have bound : 861*span L≤faceCost L := accumulated rest
    have q : span (l::L)=span L+1 := by simp [span]
    rw [splits,q] at v
    obtain ⟨x,y,z⟩ := profile parent (by omega)
    obtain ⟨a,b,c⟩ := ih rest (by omega)
    rw [Equalized,q,new_bill,x]
    simp only [singles,chains,due,List.map_cons,List.sum_cons] at y z b c ⊢
    omega

theorem stress (w : Safe L) (a : IsPath i) (b : IsGroup j) :
    2*feeAt L i j≤span L*287 := by
  obtain ⟨r,u,g⟩ := knows a (group_bound b) (different a b)
  have k := w i (path_bound a) j (group_bound b) r u
  rw [g] at k
  exact k

theorem rigid (v : Valid L) (w : Safe L) : Equalized L := by
  apply sum_rigid v
  have bound : faceCost L=
      feeAt L 6 0+feeAt L 13 1+feeAt L 21 3+feeAt L 24 7+feeAt L 25 15+feeAt L 27 30 := by
    unfold faceCost singles chains feeAt;omega
  have := stress (i:=6) (j:=0) w (by simp [IsPath]) (by simp [IsGroup])
  have := stress (i:=13) (j:=1) w (by simp [IsPath]) (by simp [IsGroup])
  have := stress (i:=21) (j:=3) w (by simp [IsPath]) (by simp [IsGroup])
  have := stress (i:=24) (j:=7) w (by simp [IsPath]) (by simp [IsGroup])
  have := stress (i:=25) (j:=15) w (by simp [IsPath]) (by simp [IsGroup])
  have := stress (i:=27) (j:=30) w (by simp [IsPath]) (by simp [IsGroup])
  omega

end Xinghan.Marked.Listen.Hear.Census.Turn
