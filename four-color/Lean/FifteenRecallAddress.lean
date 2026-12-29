import FifteenRecallSize

/-!
不知道已经走了多久。把一切能用未来复原测试分开的过去编号，恰有 4n 个。顺序按后面的无重置读出路线安排。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}

/-- First hit while using the fixed test sequence. -/
def address (n : Nat) (w : History) :=
  4 * (goal n w).1 + (((goal n w).1 + (goal n w).2)%4)

def exampleAt (n i : Nat) := sample n (i/4) ((i+3*(i/4))%4)

theorem addr_safe (p : 0<n) (w : History) : address n w < 4*n := by
  have h := (bounds p w).1
  unfold address
  omega

theorem addr_eq (p : 0<n) :
    Same n w v ↔ address n w=address n v := by
  rw [exact p,←finish_eq p]
  refine ⟨fun e => by rw [address,address,e],?_⟩
  intro t
  obtain ⟨a,b⟩ := bounds p w
  obtain ⟨c,d⟩ := bounds p v
  unfold address at t
  exact Prod.ext (by omega) (by omega)

theorem addr_hit (h : i<4*n) : address n (exampleAt n i)=i := by
  rw [address,exampleAt,onto (by omega : i/4<n) (by omega)]
  dsimp
  omega

theorem unlimited (p : 0<n) :
    Optimum (fun _ => True) (Same n) (4*n) (address n) :=
  optimal (fun w _ => addr_safe p w) (fun _ _ _ _ => addr_eq p)
    (exampleAt n) (fun _ h => ⟨trivial,addr_hit h⟩)

theorem addr_ext (p : 0<n) (e : address n w=address n v) (t : History) :
    address n (t++w)=address n (t++v) :=
  (addr_eq p).mp (observable (joined ((exact p).mp ((addr_eq p).mpr e)) t))

end Xinghan.Marked.Recall
