import FifteenTurnParity

/-!
先把原先的人群复制 k+n 份。至多 n 人换卷，每一位可以单列在一份里。式中 k 是额外那几份。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}

abbrev Moves := List (Nat × Nat)
variable {M : Moves}

def legal (M : Moves) := ∀ p∈M,p.1<31 ∧ p.2<31

def billMany (L : Cycle) (k : Nat) (M : Moves) :=
  (k:Int)*bill L+(M.map (fun p => feeAt L p.1 p.2)).sum

def payMany (l : Path) (k : Nat) (M : Moves) :=
  (k:Int)*price l+(M.map (fun p => charge l p.1 p.2)).sum

def Robust (L : Cycle) (k n : Nat) :=
  ∀ M : Moves,M.length=n → legal M →
    ∀ l,Good l → 2*billMany L k M≤span L*(2*payMany l k M+9*(n:Int))

theorem unchanged (p : bill L=143*span L) (u : Good l) (k : Nat) :
    2*((k:Int)*bill L)≤span L*(2*((k:Int)*price l)) := by
  have t := Int.mul_le_mul_of_nonneg_left (Census.floor u.2)
    (show 0≤(k:Int) by omega)
  have z := Int.mul_le_mul_of_nonneg_left t (show 0≤span L by simp [span])
  rw [p]
  rw [Int.mul_left_comm (span L) 2,Int.mul_comm 143,Int.mul_left_comm (k:Int)]
  exact Int.mul_le_mul_of_nonneg_left z (by decide)

theorem stable (v : Valid L) (w : Safe L) (k n : Nat) : Robust L k n := by
  intro M len a l h
  subst n
  induction M with
  | nil =>
    have q := unchanged (rigid v w).1 h k
    simpa [billMany,payMany] using q
  | cons p M ih =>
    have d := a p List.mem_cons_self
    have e := w _ d.1 _ d.2 _ h
    have j := ih (fun _ t => a _ (List.mem_cons_of_mem _ t))
    have x : billMany L k (p::M)=billMany L k M+feeAt L p.1 p.2 := by
      simp only [billMany,List.map_cons,List.sum_cons];omega
    have y : 2*payMany l k (p::M)+9*(((p::M).length:Int))=
        (2*payMany l k M+9*(M.length:Int))+(2*charge l p.1 p.2+9) := by
      simp only [payMany,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
        Int.natCast_one];omega
    rw [x,y,Int.mul_add (span L)]
    omega

theorem repeat_test (k n : Nat) (i j : Nat) :
    billMany L k (List.replicate n (i,j))=(k:Int)*bill L+(n:Int)*feeAt L i j ∧
    payMany l k (List.replicate n (i,j))=(k:Int)*price l+(n:Int)*charge l i j := by
  induction n with
  | zero => simp [payMany,billMany]
  | succ n ih =>
    simp only [payMany,billMany,List.replicate_succ,List.map_cons,List.sum_cons,
      Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul] at ih ⊢
    omega

theorem adverse (v : Valid L) : ∃ i<31,∃ j<31,i≠j ∧ ∃ l,Good l ∧ price l=143 ∧
    span L*287≤2*feeAt L i j ∧ charge l i j=139 := by
  apply Classical.byContradiction
  intro h
  have k (i j : Nat) (a : IsPath i) (b : IsGroup j) : 2*feeAt L i j<span L*287 := by
    obtain ⟨l,u,p⟩ := knows a (group_bound b) (different a b)
    have z := Census.floor u.2
    have := scope l i
    have := scope l j
    have t : price l=143 := by unfold charge at p;omega
    exact Int.lt_of_not_ge fun x =>
      h ⟨i,path_bound a,j,group_bound b,different a b,l,u,t,x,p⟩
  have := k 6 0 (by simp [IsPath]) (by simp [IsGroup])
  have := k 13 1 (by simp [IsPath]) (by simp [IsGroup])
  have := k 21 3 (by simp [IsPath]) (by simp [IsGroup])
  have := k 24 7 (by simp [IsPath]) (by simp [IsGroup])
  have := k 25 15 (by simp [IsPath]) (by simp [IsGroup])
  have := k 27 30 (by simp [IsPath]) (by simp [IsGroup])
  have := gapCycle v
  omega


theorem many_cost (v : Valid L) (k n : Nat) : ∃ M : Moves,M.length=n ∧ legal M ∧
    ∃ l,Good l ∧ span L*(2*payMany l k M+9*(n:Int))≤2*billMany L k M := by
  obtain ⟨i,x,j,y,_,l,u,g,p,q⟩ := adverse v
  refine ⟨List.replicate n (i,j),List.length_replicate,?_,l,u,?_⟩
  · intro a h
    have m := (List.mem_replicate.mp h).2
    rw [m];exact ⟨x,y⟩
  obtain ⟨a,b⟩ := repeat_test (L:=L) (l:=l) k n i j
  have h : 143*span L≤bill L := base_cost (fun t r => (v _ r).2)
  have w := Int.mul_le_mul_of_nonneg_left h (show 0≤(k:Int) by omega)
  have s := Int.mul_le_mul_of_nonneg_left p (show 0≤(n:Int) by omega)
  rw [a,b,g,q,show 2*((k:Int)*143+n*139)+9*(n:Int)=2*((k:Int)*143)+(n:Int)*287 by omega,
    Int.mul_add (span L),Int.mul_left_comm (span L) 2,Int.mul_left_comm (span L) (k:Int),
    Int.mul_comm (span L) 143,Int.mul_left_comm (span L) (n:Int)]
  rw [Int.mul_left_comm (n:Int) 2] at s
  omega

theorem many_minimax (k n : Nat) :
    Robust (canvas mirrorSix) k n ∧ Robust (canvas halfTurn) k n ∧ Robust (canvas ring) k n ∧
    ∀ L,Valid L → ∃ M : Moves,M.length=n ∧ legal M ∧
       ∃ l,Good l ∧ span L*(2*payMany l k M+9*(n:Int))≤2*billMany L k M :=
  ⟨stable (valid_chart _) minimax.2.1.2 k n,
   stable (valid_chart _) minimax.2.2.1.2 k n,
   stable (valid_chart _) minimax.2.2.2.2 k n,fun _ v => many_cost v k n⟩

end Xinghan.Marked.Listen.Hear.Census.Turn
