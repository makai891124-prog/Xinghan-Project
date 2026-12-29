import FifteenRecallParity

/-!
已走 k≥2n−1 步。若 k 为偶数，尚余 n+1 步恰好足以保留全部区别，若 k 为奇数，n 步就够。两种情形都以相同时长的两段记录给出下界。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}

theorem enough_length (h : 3≤n) (o : n%2=1) (s : 2*n≤k+1)
    (r : l+k%2<n+1) :
    ∃ w v : History, w.length=k ∧ v.length=k ∧ By n l w v ∧ ¬Same n w v := by
  have witness (x y u z : Nat) (a : x<n) (b : y<4) (c : u<n) (d : z<4)
      (m : (x+y)%2=k%2) (f : (u+z)%2=k%2)
      (aa : l<x+y) (bb : l<u+z) (ne : y≠z) :
      ∃ w v : History, w.length=k ∧ v.length=k ∧ By n l w v ∧ ¬Same n w v := by
    obtain ⟨w,aw,bw⟩ := scheduled o s a b m
    obtain ⟨v,av,bv⟩ := scheduled o s c d f
    refine ⟨w,v,aw,av,(closed h).mpr (.inr ?_),?_⟩
    · rw [dist,dist,bw,bv]
      exact ⟨aa,bb⟩
    intro e
    have p : 0<n := by omega
    have t := (finish_eq p).mpr ((exact p).mp e)
    rw [bw,bv] at t
    exact ne (congrArg Prod.snd t)
  by_cases e : k%2=0
  · apply witness (n-1) 2 (n-2) 3 <;> omega
  apply witness (n-1) 1 (n-1) 3 <;> omega

theorem exact_room (h : 3≤n) (o : n%2=1) (s : 2*n≤k+1) (x : Fin n)
    (z : Xinghan.Boundary.Color) :
    (∀ w v : History, w.length=k → v.length=k →
      TogetherOn x z k l w v → Same n w v) ↔ n+1≤l+k%2 := by
  constructor
  · intro g
    apply Classical.byContradiction
    intro t
    obtain ⟨w,v,a,b,c,d⟩ := enough_length h o s (Nat.lt_of_not_ge t)
    exact d (g w v a b ((fixed h x z a b).mpr c))
  intro e w v a b u
  exact sharp_upper o (by omega) a b ((fixed h x z a b).mp u) e

theorem depth_table :
    (List.range 8).map (needed 5 20)=[2,2,5,5,9,9,10,10] ∧
    (List.range 8).map (needed 5 19)=[1,3,3,7,7,10,10,10] := by decide

end Xinghan.Marked.Recall
