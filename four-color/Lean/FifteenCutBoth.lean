import FifteenCutMount

/-!
双控制。列内分配一次，再按整列调序一次。两种操作都能用时，只剩总点数和单列上限。
-/
namespace Xinghan.Marked.Cut

open Wheel

def applied (a : Nat) := if a=0 then A else if a=1 then B else if a=2 then C else F

theorem fit {x : Nat} (h : x≤3) :
    (applied x).1+(applied x).2=x ∧ (applied x).1≤2 ∧ (applied x).2≤2 := by
  rcases (show x=0 ∨ x=1 ∨ x=2 ∨ x=3 by omega) with rfl|rfl|rfl|rfl <;> decide

theorem prepare {p : List Nat} (h : p.sum=p.length) (k : ∀ x∈p, x≤3)
    (u : ∃ x∈p, 2≤x) (n : 3≤p.length) :
    bill (p.map applied)=p ∧ winning (p.map applied) := by
  have b : bill (p.map applied)=p := by
    rw [bill,List.map_map]
    exact List.map_congr_left (g:=id) (fun _ m => (fit (k _ m)).1) |>.trans (List.map_id _)
  refine ⟨b,(inventory (by simpa using n)).mpr ⟨?_,?_,?_,?_⟩⟩
  · intro t e
    obtain ⟨x,l,rfl⟩ := List.mem_map.mp e
    obtain ⟨a,c,d⟩ := fit (k x l)
    exact ⟨c,d,by rw [a];exact k x l⟩
  · rw [←bill_shift,b,height,h];simp
  · intro t
    obtain ⟨x,y,g⟩ := u
    have a := t _ (List.mem_map.mpr ⟨x,y,rfl⟩)
    have l := (fit (k _ y)).1
    rw [a] at l
    change 1=x at l
    omega
  intro t
  obtain ⟨x,y,g⟩ := u
  have a := t _ (List.mem_map.mpr ⟨x,y,rfl⟩)
  have l := (fit (k _ y)).1
  rw [a] at l
  change 1=x at l
  omega

theorem available {p : List Nat} (n : 3≤p.length) :
    (∃ s, bill s=p ∧ winning s) ↔ p.sum=p.length ∧ ∀ x∈p, x≤3 := by
  constructor
  · rintro ⟨s,rfl,w,t,l⟩
    have a : (bill s).Perm (bill w) := t.map _
    have z := bill_shift w
    rw [must_balance l] at z
    unfold height at z
    refine ⟨by rw [a.sum_nat,a.length_eq];omega,fun x m => ?_⟩
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp (a.subset m)
    exact (allowable l i h).2.2
  rintro ⟨h,k⟩
  by_cases m : ∃ x∈p, 2≤x
  · exact ⟨_,prepare h k m n⟩
  have u : ∀ x∈p, x<2 := fun _ a => Nat.lt_of_not_ge (fun z => m ⟨_,a,z⟩)
  obtain ⟨e,b⟩ := slender (p.length-2)
  rw [show p.length-2+2=p.length by omega,←(low_sum p u).2 h] at e
  exact ⟨_,e,_,List.Perm.refl _,b⟩

theorem mixed : let w : Strip := [(3,0),C,A,A,A]
    ¬ winning w ∧ (¬∃ s : Strip, bill s=bill w ∧ solo s=1) ∧
      (∃ s, bill s=bill w ∧ winning s) := by
  dsimp
  refine ⟨?_,?_,?_⟩
  · intro a
    have k := ((inventory (by decide)).mp a).1 (3,0) List.mem_cons_self
    exact absurd k.1 (by decide)
  · intro z
    have u := ((quota_iff (by decide)).mp z).2 [3,2] [0,0,0] [] _ rfl
      (List.nil_append _).symm
    exact absurd u (by decide)
  apply (available (by decide)).mpr
  exact ⟨by decide,by simp [bill,A,C]⟩


theorem real_both {α : Type} [DecidableEq α] {x a : α} {v : List α}
    (h : (x::v).Nodup) (e : (x::v).getLast?=some a) (n : 3≤(x::v).length)
    (p : List Nat) (l : p.length=(x::v).length) :
    (∃ t b r, (∃ s, bill s=p ∧ s.Perm (tape (x::v) (fun i => t i+b i) r)) ∧
      shines x a v t b r) ↔ p.sum=p.length ∧ ∀ z∈p, z≤3 := by
  rw [mount h e (fun w => ∃ s, bill s=p ∧ s.Perm w),←available (p:=p) (by omega)]
  constructor
  · exact fun ⟨w,_,⟨s,k,y⟩,z⟩ => ⟨_,k,_,y,z⟩
  rintro ⟨s,k,w,y,z⟩
  exact ⟨w,by rw [←l,←k,←y.length_eq];simp [bill],⟨s,k,y⟩,z⟩

end Xinghan.Marked.Cut
