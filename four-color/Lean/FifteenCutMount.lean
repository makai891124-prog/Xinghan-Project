import FifteenCutPermute

/-!
把任意列序列放回原来的棱柱边名，接通两种控制与原始固定膜的标记求值。
-/
namespace Xinghan.Marked.Cut

open Wheel

variable {α : Type} [DecidableEq α]

theorem address {v : List α} (a : v.Nodup) {s : Strip} (l : s.length=v.length) :
    ∃ d r, tape v d r=s := by
  induction v generalizing s with
  | nil =>
    simp at l
    exact ⟨fun _ => 0,fun _ => 0,l.symm⟩
  | cons x v ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp a
    cases s with
    | nil => simp at l
    | cons k s =>
      obtain ⟨d,r,p⟩ := ih t (s:=s) (by simpa using l)
      let f := fun i => if i=x then k.1 else d i
      let g := fun i => if i=x then k.2 else r i
      have h : tape v f g=tape v d r := by
        apply List.map_congr_left
        intro i m
        have u : i≠x := by intro q;subst i;contradiction
        simp [f,g,u]
      refine ⟨f,g,?_⟩
      change (f x,g x)::tape v f g=k::s
      rw [h,p];simp [f,g]

variable {x a : α} {v : List α}

def shines (x a : α) (v : List α) (t b r : α → Nat) :=
  (marks x a v t b r).length=(x::v).length ∧
  AtEdge.live (prism x a v) (marks x a v t b r) ∧
  readAt x a v t b r=1

theorem seated (h : (x::v).Nodup) (e : (x::v).getLast?=some a)
    (t b r : α → Nat) :
    shines x a v t b r ↔ solo (tape (x::v) (fun i => t i+b i) r)=1 := by
  constructor
  · rintro ⟨l,_,y⟩
    simpa [solo] using (complete h e l).2.mp y
  intro p
  have m := must_balance p
  have l : (marks x a v t b r).length=(x::v).length := by
    rw [count_marks e,times,times]
    simp [shift,tape,List.map_map,Function.comp_def] at m
    rw [show (fun i => r i)=r by rfl] at m
    simp;omega
  exact ⟨l,(complete h e l).1,(complete h e l).2.mpr (by simpa [solo] using p)⟩

theorem mount (h : (x::v).Nodup) (e : (x::v).getLast?=some a)
    (P : Strip → Prop) :
    (∃ t b r, P (tape (x::v) (fun i => t i+b i) r) ∧ shines x a v t b r) ↔
    ∃ w : Strip, w.length=(x::v).length ∧ P w ∧ solo w=1 := by
  constructor
  · rintro ⟨t,b,r,u,l⟩
    exact ⟨_,by simp [tape],u,(seated h e ..).mp l⟩
  rintro ⟨w,f,q,z⟩
  obtain ⟨d,r,k⟩ := address h f
  refine ⟨d,fun _ => 0,r,?_,(seated h e ..).mpr ?_⟩ <;> simpa only [Nat.add_zero,k]

theorem real_quota (h : (x::v).Nodup) (e : (x::v).getLast?=some a)
    (n : 3≤(x::v).length) (p : List Nat) (l : p.length=(x::v).length) :
    (∃ t b r, bill (tape (x::v) (fun i => t i+b i) r)=p ∧ shines x a v t b r) ↔
    p.sum=p.length ∧ narrow p := by
  rw [mount h e (fun w => bill w=p),←quota_iff (s:=p) (by omega)]
  constructor
  · exact fun ⟨w,_,t,b⟩ => ⟨w,t,b⟩
  rintro ⟨w,t,b⟩
  exact ⟨w,by rw [←l,←t];simp [bill],t,b⟩

theorem real_swap (h : (x::v).Nodup) (e : (x::v).getLast?=some a)
    (n : 3≤(x::v).length) (s : Strip) (l : s.length=(x::v).length) :
    (∃ t b r, s.Perm (tape (x::v) (fun i => t i+b i) r) ∧ shines x a v t b r) ↔
    admissible s ∧ shift s=0 ∧ ¬ uniform s B ∧ ¬ uniform s D := by
  rw [mount h e (fun w => s.Perm w),←inventory (s:=s) (by omega)]
  constructor
  · exact fun ⟨w,_,t,b⟩ => ⟨w,t,b⟩
  exact fun ⟨w,t,b⟩ => ⟨w,t.length_eq.symm.trans l,t,b⟩

end Xinghan.Marked.Cut
