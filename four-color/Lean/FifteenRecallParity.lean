import FifteenRecallRoom

/-!
两只钟里的第二只每步必转四分之一圈。走过的时间和最快回家所需的时间同奇偶。经过足够多的层，每个相应奇偶性的终点都能到达。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}

theorem flipTwo (o : n%2=1) (y : j<4) (t : i%2=j%2) (b : i%4≠j) :
    (i+2*n)%4=j := by
  have u : i%4%2=j%2 := by omega
  have v : i%4=j+2 ∨ i%4+2=j := by omega
  rcases v with v|v <;> omega

theorem scheduled (o : n%2=1) (s : 2*n≤k+1) (x : i<n) (y : j<4)
    (t : (i+j)%2=k%2) :
    ∃ w : History, w.length=k ∧ goal n w=(i,j) := by
  let a := neg n i
  have u : a<n := neg_lt (by omega) x
  have inv : neg n a=i := neg_neg x
  have f (m : Nat) (r : m%n=a) (h : m≤k)
      (l : (i+2*m+3*k)%4=j) : goal n (atTime k m)=(i,j) := by
    simp only [goal,finish,clock,atTime,word_s,word_t,r,inv,Prod.mk.injEq,true_and]
    omega
  by_cases b : (i+2*a+3*k)%4=j
  · exact ⟨atTime k a,by rw [atTime,word_len];omega,
        f a (Nat.mod_eq_of_lt u) (by omega) b⟩
  exact ⟨atTime k (a+n),by rw [atTime,word_len];omega,
    f (a+n) (by rw [Nat.add_mod_right,Nat.mod_eq_of_lt u]) (by omega) (by
      rw [Nat.mul_add,←Nat.add_assoc,Nat.add_right_comm _ (2*n)]
      exact flipTwo o y (by omega) b)⟩

theorem parity (n : Nat) (w : History) : dist n w%2=w.length%2 := by
  have a := counts w
  simp only [dist,goal,finish,clock]
  omega

theorem sharp_upper (o : n%2=1) (p : 0<n) (a : w.length=k) (b : v.length=k)
    (e : By n l w v) (r : n+1≤l+k%2) : Same n w v := by
  by_cases c : k%2=0
  · exact enough p (fun _ i => e _ (by omega))
  rw [exact p,←finish_eq p]
  by_cases x : dist n w≤l
  · exact early p e x
  by_cases y : dist n v≤l
  · exact (early p (fun _ i => (e _ i).symm) y).symm
  have u := parity n w
  have t := parity n v
  obtain ⟨al,ar⟩ := bounds p w
  obtain ⟨bl,br⟩ := bounds p v
  unfold dist at *
  exact Prod.ext (by omega) (by omega)

end Xinghan.Marked.Recall
