import FifteenTurnPerson

/-!
对任意有限库，先均匀抽一张程序单，再对每份输入单独从头执行。六轮的下界连允许自适应、重复、超长问序的有限库也成立。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {x y : State} {s : Physical} {U : List Physical}

def Library (U : List Physical) := ∀ s∈U,Served s
def deploy (L : Cycle) := L.map Prior.halt

theorem exact_shift (a : x.total=.b) (p : picture x=faceAt i) (b : y.total=.b) (q : picture y=faceAt j)
    (v : Valid L) : realSum (deploy L) x y=feeAt L i j := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    have t := ih (fun _ f => v _ (List.mem_cons_of_mem _ f))
    change realSum (Prior.halt l::deploy L) x y=_
    rw [show realSum (Prior.halt l::deploy L) x y=
      realBill (Prior.halt l) x y+realSum (deploy L) x y from List.sum_cons,
      exchange a p b q (v _ List.mem_cons_self),t]
    simp only [feeAt,new_bill,charge,due,List.map_cons,List.sum_cons]
    omega

theorem compress (w : Library U) : ∃ L,Valid L ∧ span L=(U.length:Int) ∧
    ∀ x y,realSum (deploy L) x y≤realSum U x y := by
  induction U with
  | nil => exact ⟨[],by simp [Valid],rfl,fun _ _ => Int.le_refl _⟩
  | cons s U ih =>
    obtain ⟨L,v,r,k⟩ := ih (fun _ p => w _ (List.mem_cons_of_mem _ p))
    obtain ⟨l,u,z⟩ := reduce (w _ List.mem_cons_self)
    refine ⟨l::L,?_,?_,?_⟩
    · intro a h
      rcases List.mem_cons.mp h with rfl|b
      · exact u
      exact v _ b
    · simp only [span,List.length_cons,Int.natCast_add,Int.natCast_one] at r ⊢
      omega
    intro x y
    change realBill (Prior.halt l) x y+realSum (deploy L) x y≤
      realBill s x y+realSum U x y
    exact Int.add_le_add (z x y) (k x y)

theorem real_lower (w : Library U) :
    ∃ x y : State,x.total=P.b ∧ y.total=P.b ∧ picture x≠picture y ∧
      ∃ s,Served s ∧ (U.length:Int)*(2*realBill s x y+9)≤2*realSum U x y := by
  obtain ⟨L,u,a,t⟩ := compress w
  obtain ⟨i,c,j,d,neq,r,v,_,k,g⟩ := adverse u
  obtain ⟨x,m,h⟩ := Census.actual c
  obtain ⟨y,n,p⟩ := Census.actual d
  have z := t x y
  rw [exact_shift m h n p u] at z
  refine ⟨x,y,m,n,?_,_,stoppable v,?_⟩
  · rw [h,p]
    exact fun e => neq (distinct c d e)
  rw [exchange m h n p v,g,← a]
  exact Int.le_trans k (by omega)

theorem real_upper (v : Valid L) (w : Safe L) :
    Library (deploy L) ∧ ∀ x y : State,x.total=P.b → y.total=P.b →
      ∀ s,Served s → 2*realSum (deploy L) x y≤((deploy L).length:Int)*(2*realBill s x y+9) := by
  constructor
  · intro s a
    obtain ⟨l,b,rfl⟩ := List.mem_map.mp a
    exact stoppable (v l b)
  intro x y h g s a
  obtain ⟨i,c,p⟩ := reached x h
  obtain ⟨j,d,q⟩ := reached y g
  obtain ⟨l,u,t⟩ := reduce a
  have k := t x y
  rw [exchange h p g q u] at k
  rw [exact_shift h p g q v,show ((deploy L).length:Int)=span L by simp [deploy,span]]
  apply Int.le_trans (w _ c _ d l u)
  exact Int.mul_le_mul_of_nonneg_left (by omega) (by simp [span])

theorem benchmark : Valid (canvas halfTurn) ∧ Safe (canvas halfTurn) := minimax.2.2.1

theorem paper_limit (u : Library U) (a : U≠[])
    (h : ∀ x y : State,x.total=P.b → y.total=P.b →
      ∀ s,Served s → 2*realSum U x y≤(U.length:Int)*(2*realBill s x y+9)) :
    6≤U.length := by
  obtain ⟨L,w,f,k⟩ := compress u
  have d : Safe L := by
    intro i c j b l m
    obtain ⟨x,t,p⟩ := Census.actual c
    obtain ⟨y,r,q⟩ := Census.actual b
    have s := h x y t r _ (stoppable m)
    have z := k x y
    rw [exchange t p r q m] at s
    rw [exact_shift t p r q w] at z
    rw [f]
    omega
  have e : L≠[] := by
    intro neq
    subst L
    simp [span] at f
    exact a (List.eq_nil_of_length_eq_zero (by omega))
  have := least_cycle e w d
  unfold span at f
  omega

end Xinghan.Marked.Listen.Hear.Census.Turn
