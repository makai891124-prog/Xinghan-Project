import FifteenRecallSilence

/-!
用一个固定的顺序读出未知地址，最后只剩一个可能时无需再问。与任意策略下界合并。每个前缀都有对应的实际面表与环带信号。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}

open Policy

/-- Probe the first j addresses in order, starting at i. -/
def sweep : Nat → Nat → Policy
  | i,0 => stop i
  | i,j+1 => ask (tour i) (stop i) (sweep (i+1) j)

theorem reads (a : i≤address n w) (b : address n w≤i+j)
    (c : i+j<4*n) : decision n w (sweep i j)=address n w := by
  induction j generalizing i with
  | zero => rw [sweep,decision]; omega
  | succ j ih =>
    rw [sweep,decision]
    split
    · rename_i h
      exact ((scan (by omega : i<4*n)).mp h).symm
    rename_i h
    have k := mt (scan (w:=w) (by omega : i<4*n)).mpr h
    exact ih (by omega) (by omega) (by omega)

theorem budget (n i j : Nat) (w : History) : cost n w (sweep i j)≤j := by
  induction j generalizing i with
  | zero => exact Nat.le_refl 0
  | succ j ih =>
    rw [sweep,cost]
    split
    · rw [cost]; omega
    have := ih (i+1)
    omega

theorem exact_count (p : 0<n) :
    (∃ P : Policy, (∀ w, decision n w P=address n w) ∧
      ∀ w, cost n w P≤k) ↔ 4*n-1≤k := by
  refine ⟨fun ⟨P,e,l⟩ => lower p P e l,fun b => ?_⟩
  refine ⟨sweep 0 (4*n-1),fun w => ?_,fun w => Nat.le_trans (budget ..) b⟩
  have := addr_safe p w
  exact reads (by omega) (by omega) (by omega)

theorem scan_on_graph (h : 3≤n) (o : n%2=1) (x : Fin n)
    (z : Xinghan.Boundary.Color) (a : i<4*n) (w : History) :
    let t := tour i ++ w
    let f := trail x t
    Needle.Signal (Needle.rings n t.length) (Needle.seam t.length f)
      (Needle.tip t.length f) ∧
    ((f t.length=x ∧ Latitude.spin f z t.length=z) ↔ address n w=i) :=
  ⟨(real_pair h o x _).2,(returns (by omega) x z _).trans (scan a)⟩

theorem home_at_five :
    Home 5 (word 0 20) ∧ ¬Home 5 (word 5 15) ∧
    (clock 5 (word 0 20)).1=(clock 5 (word 5 15)).1 := by unfold Home; decide

theorem blind_cases :
    size 5 20 0=10 ∧ size 5 19 1=20 ∧ size 5 15 5=320 ∧
    size 5 10 10=10240 ∧ size 5 0 20=1048576 ∧
    capacity 5 5 [5,5,5]=1296 := by decide

end Xinghan.Marked.Recall
