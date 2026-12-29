import FifteenSelectorEarliest

/-!
将相反灯号的两段路重新放到同一张实际图上。另附五列图的 20 步同像与 6 步后续。
-/
namespace Xinghan.Marked.Selector

open Recall
variable {p q r n k l i a b : Nat} {w v t u : History} {x y : Bool}

theorem face_pair (h : 3≤n) (o : n%2=1) (b : 9≤r) (x : Fin n) :
    ∃ w v : History, Real n (first n) x (by omega) w ∧
      Real n (first n) x (by omega) v ∧ record 1 2 r w=record 1 2 r v ∧
      Lit x (true,true) (first n) w ∧ ¬Lit x (true,true) (first n) v := by
  obtain ⟨w,v,ew,ev,t,a,c⟩ := sharp h o b
  refine ⟨w,v,real h o x ew,real h o x ev,t,?_,?_⟩
  · rw [←ew]
    exact (returns (by omega) x (true,true) w).mpr a
  rw [←ev]
  exact mt (returns (by omega) x (true,true) v).mp c

def base (x : Bool) : History := x :: [false,true,false]
def erased (x : Bool) := List.replicate 16 false ++ base x
def answer := word 4 2

theorem lost_five : Blind 1 2 15 (erased false) (erased true) := by
  apply obscure (w:=[true,false]) (x:=false) (r:=15) (p:=1) (q:=2)
  unfold ambiguous;decide

theorem still_hidden :
    record 1 2 15 (answer++erased false)=record 1 2 15 (answer++erased true) ∧
    Home 5 (answer++erased false) ∧ ¬Home 5 (answer++erased true) := by
  exact ⟨lost_five answer,by unfold Home;decide,by unfold Home;decide⟩

theorem same_tag :
    (send 1 2 15 (base false)).1=(send 1 2 15 (base true)).1 ∧
    (send 1 2 15 (base false)).2=[false] ∧ (send 1 2 15 (base true)).2=[true] := by
  decide

end Xinghan.Marked.Selector
