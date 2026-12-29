import FifteenCutAssign

/-!
给定每列总点数，允许在本列的两个圈边与横档间重排。总点数等于圈长且前缀高度的宽度不超过二，是可见一份回返的充要条件。
-/
namespace Xinghan.Marked.Cut

open Wheel

theorem low_sum (s : List Nat) (b : ∀ a∈s, a<2) :
    s.sum≤s.length ∧ (s.sum=s.length → s=List.replicate s.length 1) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    obtain ⟨t,f⟩ := ih (fun _ z => b _ (List.mem_cons_of_mem _ z))
    have g := b i List.mem_cons_self
    rw [List.sum_cons,List.length_cons,List.replicate_succ]
    refine ⟨by omega,fun k => ?_⟩
    rw [show i=1 by omega]
    exact congrArg (List.cons 1) (f (by omega))

theorem same_number {u v : Strip} (a : same u v) : solo u=solo v := by
  rw [solo,solo,gives_same a]

def thin (k : Nat) := pad 1 [3] k

theorem slender (k : Nat) :
    bill (thin k)=List.replicate (k+2) 1 ∧ solo (thin k)=1 := by
  constructor
  · have h : List.replicate (k+2) 1=[1]++List.replicate k 1++[1] := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ,ih,List.replicate_succ (n:=k)]
        rfl
    rw [h]
    simp [bill,thin,pad,delay,make]
  rw [thin,same_number (unchanged (Or.inr (Or.inl rfl)) k [3])]
  rfl

theorem possible {s : List Nat} (l : 2≤s.length) (h : height s=0)
    (g : narrow s) : ∃ w : Strip, bill w=s ∧ solo w=1 := by
  by_cases b : ∃ a∈s, 2≤a
  · obtain ⟨i,z⟩ := (width _).mp g
    exact ⟨lay s i,(assigned z).1,forced z h b⟩
  have a : ∀ x∈s, x<2 := by
    intro x u
    exact Nat.lt_of_not_ge (fun t => b ⟨x,u,t⟩)
  have e := (low_sum s a).2 (by unfold height at h;omega)
  obtain ⟨f,p⟩ := slender (s.length-2)
  exact ⟨_,by rw [f,show s.length-2+2=s.length by omega];exact e.symm,p⟩

theorem bright_start {w : Strip} (h : solo w=1) : ∃ i, i≤2 ∧ flow w i=some i := by
  apply Classical.byContradiction
  intro n
  have g (i : Nat) (b : i≤2) : back w i=false := by
    simp [back];exact fun z => n ⟨_,b,z⟩
  simp [solo,fixed,g 0 (by decide),g 1 (by decide),g 2 (by decide)] at h

theorem quota_iff {s : List Nat} (l : 2≤s.length) :
    (∃ w : Strip, bill w=s ∧ solo w=1) ↔ s.sum=s.length ∧ narrow s := by
  constructor
  · rintro ⟨w,rfl,h⟩
    have t := bill_shift w
    rw [must_balance h] at t
    obtain ⟨i,a,b⟩ := bright_start h
    exact ⟨by unfold height at t;omega,(width _).mpr ⟨i,necessary a b⟩⟩
  rintro ⟨p,q⟩
  exact possible l (by unfold height;omega) q

end Xinghan.Marked.Cut
