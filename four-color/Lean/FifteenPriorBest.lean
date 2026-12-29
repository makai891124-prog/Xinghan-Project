import FifteenPriorMass

/-!
整数权重下，两类最优值都能取到。见亮任务总能取五个排好次序的连通问题，交卷任务总能选择两侧各自连通且权重和最大的一张答卷。
-/
namespace Xinghan.Marked.Listen.Hear.Prior

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task Mean

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}
variable {L R T : List Border}
variable {W : Weights}

theorem attain {α : Type} {P : α → Prop} (f : α → Int)
    (h : ∃ x,P x) (p : ∀ x,P x → 0≤f x) :
    ∃ x,P x ∧ ∀ y,P y → f x≤f y := by
  obtain ⟨x,u⟩ := h
  have q (n : Nat) (e : ∃ x,P x ∧ f x≤(n:Int)) :
      ∃ x,P x ∧ ∀ y,P y → f x≤f y := by
    induction n with
    | zero =>
      obtain ⟨x,i,m⟩ := e
      exact ⟨x,i,fun y j => Int.le_trans m (p y j)⟩
    | succ n ih =>
      by_cases k : ∃ x,P x ∧ f x≤(n:Int)
      · exact ih k
      obtain ⟨x,i,m⟩ := e
      refine ⟨x,i,?_⟩
      intro y w
      have a : ¬f y≤(n:Int) := fun t => k ⟨y,w,t⟩
      omega
  exact q (f x).toNat ⟨x,u,by omega⟩

def Eligible (F : Paint) := ¬Constant F ∧ GoodSide F

def Highest (W : Weights) (F : Paint) :=
  Eligible F ∧ ∀ G,Eligible G → mass W (people G)≤mass W (people F)

theorem one_valid : Eligible Mean.six := by
  refine ⟨?_,needed ⟨_,rim 3,rfl,sleeping,roads⟩⟩
  rintro ⟨z,h⟩
  have a : false=true := (h (.z,false)).trans (h (.z,true)).symm
  cases a

theorem largest (W : Weights) : ∃ F,Highest W F := by
  obtain ⟨F,h,g⟩ := attain (fun G => size W-mass W (people G))
    ⟨_,one_valid⟩ (fun _ _ => Int.sub_nonneg.mpr (people_le ..))
  refine ⟨F,h,?_⟩
  intro G a
  have := g G a
  omega

theorem best_hunt (W : Weights) :
    ∃ l : List Border,l.length=5 ∧ Connected l ∧ Single (halt l) ∧ Wins (halt l) ∧
      ∀ s, Single s → Wins s → pay W (halt l)≤pay W s := by
  obtain ⟨s,⟨i,j⟩,m⟩ := attain (P:=fun s => Single s ∧ Wins s)
    (pay W) ⟨_,points,lit⟩ (fun t _ => pay_nonneg W t)
  obtain ⟨l,u,k,a,b,c⟩ := speedup i j
  exact ⟨l,u,k,a,b,fun t p q => Int.le_trans (less_time c) (m t ⟨p,q⟩)⟩

end Xinghan.Marked.Listen.Hear.Prior
