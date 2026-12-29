import FifteenSelectorShortWords

/-!
半数阈值、窗口至少十步。对于任意奇数 n≥3，最早发生同一份公开记录对应相反终点灯号的步数恰好为 n+(n%4)。明确给出每一对，不用搜索。
-/
namespace Xinghan.Marked.Selector

open Recall
variable {p q r n k l i a b : Nat} {w v t u : History} {x y : Bool}

theorem stretch (h : 3≤n)
    (a : (true::w).length=k) (b : v.length=w.length)
    (d : sl (true::w)=i) (u : sl (true::v)+1=i)
    (s : k=i+n%4) (g : i≤n)
    (e : record 1 2 r (true::w)=record 1 2 r (true::v)) :
    Failure n 1 2 r (first n) := by
  let z := List.replicate (n-i) true
  have l : (z++(true::w)).length=first n := by
    rw [List.length_append,a,first]
    unfold z
    rw [List.length_replicate]
    omega
  have j : sl (z++(true::w))=n := by
    have f : sl z=n-i := by simp [sl,z]
    rw [show sl (z++(true::w))=sl z + sl (true::w) by simp [sl],d,f]
    omega
  refine ⟨z++(true::w),z++(true::v),l,?_,repeat_same (w:=w) (v:=v) b.symm e (n-i),?_,?_⟩
  · simpa only [List.length_append,List.length_cons,b] using l
  · have y := counts (z++(true::w))
    rw [j,l,first] at y
    rw [Home,clock,j,Nat.mod_self,Prod.mk.injEq]
    exact ⟨rfl,by omega⟩
  have m : sl (z++(true::v))=n-1 := by
    have f : sl z=n-i := by simp [sl,z]
    rw [show sl (z++(true::v))=sl z + sl (true::v) by simp [sl],f]
    omega
  rw [Home,clock,m,Nat.mod_eq_of_lt (by omega : n-1<n),Prod.mk.injEq]
  omega

theorem sharp (h : 3≤n) (o : n%2=1) (b : 9≤r) : Failure n 1 2 r (first n) := by
  by_cases l : n=3
  · subst n;exact three_words (by omega)
  by_cases s : n%4=1
  · exact stretch (w:=fiveA.tail) (v:=fiveB.tail) (k:=6) (i:=5) h
      rfl rfl rfl rfl (by omega) (by omega) (five_words (by omega))
  exact stretch (w:=sevenA.tail) (v:=sevenB.tail) (k:=10) (i:=7) h
    rfl rfl rfl rfl (by omega) (by omega) (seven_words b)

theorem exact_lamp (h : 3≤n) (o : n%2=1) (b : 9≤r) :
    (∃ l≤k, Failure n 1 2 r l) ↔ n+n%4≤k := by
  constructor
  · rintro ⟨l,g,w,v,a,_,t,u,d⟩
    apply Classical.byContradiction
    intro e
    exact d ((lamp h (by decide : 1<2) (by unfold first;omega) t).mp u)
  exact fun a => ⟨_,a,sharp h o b⟩

end Xinghan.Marked.Selector
