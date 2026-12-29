import FifteenRecallReadout

/-!
即使下一次提问可以根据先前的回答而变，甚至允许把机器无代价复位重问，一次“否”至多划掉一个状态。下界约束实际会出现的分支。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}

theorem count_missed (s : List Nat)
    (h : ∀ i<k, i ∉ s → ∀ j<k, j ∉ s → i=j) : k≤s.length+1 := by
  have bound (l : List Nat) (b : ∀ i<k, i ∈ l) : k≤l.length := by
    have u : List.range k ⊆ l := fun _ i => b _ (List.mem_range.mp i)
    simpa using List.nodup_range.length_le_of_subset u
  by_cases e : ∃ i, i<k ∧ i ∉ s
  · obtain ⟨i,a,b⟩ := e
    apply bound (i::s)
    intro j c
    rw [List.mem_cons]
    by_cases d : j ∈ s
    · exact .inr d
    exact .inl (h _ c d _ a b)
  apply Nat.le_trans (bound s ?_) (Nat.le_succ _)
  exact fun i a => Classical.byContradiction (fun b => e ⟨i,a,b⟩)

inductive Policy where
  | stop (out : Nat)
  | ask (test : History) (yes no : Policy)

open Policy

def decision (n : Nat) (w : History) : Policy → Nat
  | stop i => i
  | ask t y z => if clock n (t++w)=(0,0) then decision n w y else decision n w z

def cost (n : Nat) (w : History) : Policy → Nat
  | stop _ => 0
  | ask t y z => 1 + if clock n (t++w)=(0,0) then cost n w y else cost n w z

def silence : Policy → List History
  | stop _ => []
  | ask t _ z => t::silence z

def missed (n : Nat) (P : Policy) (k i : Nat) :=
  i ∉ (((silence P).take k).map (key n))

theorem quiet (p : 0<n) (P : Policy) (c : cost n w P ≤ k)
    (a : missed n P k (address n w))
    (b : missed n P k (address n v)) : decision n w P=decision n v P := by
  induction P generalizing k with
  | stop => rfl
  | ask t y z ihy ihz =>
    cases k with
    | zero => rw [cost] at c; omega
    | succ l =>
      simp only [missed,silence,List.take_succ_cons,List.map_cons,List.mem_cons,
        not_or] at a b
      have aw : clock n (t++w) ≠ (0,0) := mt (singleton p).mp a.1
      have bv : clock n (t++v) ≠ (0,0) := mt (singleton p).mp b.1
      rw [cost,ite_eq_right aw] at c
      rw [decision,decision,ite_eq_right aw,ite_eq_right bv]
      exact ihz (k:=l) (by omega) a.2 b.2

theorem lower (p : 0<n) (P : Policy)
    (ok : ∀ w, decision n w P=address n w) (all : ∀ w, cost n w P≤k) :
    4*n-1 ≤ k := by
  have r := count_missed (k:=4*n) (((silence P).take k).map (key n)) (by
    intro i hi a j hj b
    have h := quiet (v:=exampleAt n j) p P (all (exampleAt n i))
      (by rwa [addr_hit hi]) (by rwa [addr_hit hj])
    rwa [ok,ok,addr_hit hi,addr_hit hj] at h)
  simp only [List.length_map,List.length_take] at r
  omega

end Xinghan.Marked.Recall
