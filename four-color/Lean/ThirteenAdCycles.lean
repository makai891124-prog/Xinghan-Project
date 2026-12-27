import ThirteenAdWalks

/-! 先按同一张有向表拆出简单圈，再给各个圈读数。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Ten (Edge)

variable {V : Type} {a b : V} {es : List (Edge V)} {R : V → V → Prop}
  {xs : List (List (Edge V))}

def SimpleIn (R : V → V → Prop) (es : List (Edge V)) :=
  ∃ a, Travel R a a es ∧ (es.map Prod.fst).Nodup ∧ 0 < es.length

def SplitInto (R : V → V → Prop) (es : List (Edge V)) (xs : List (List (Edge V))) :=
  es.Perm xs.flatten ∧ ∀ ts ∈ xs, SimpleIn R ts

theorem SplitInto.merge {ts : List (Edge V)} {ys : List (List (Edge V))}
    (s : SplitInto R es xs) (t : SplitInto R ts ys) :
    SplitInto R (es ++ ts) (xs ++ ys) := by
  refine ⟨by rw [List.flatten_append]; exact s.1.append t.1,?_⟩
  exact fun z e => (List.mem_append.mp e).elim (s.2 z) (t.2 z)

theorem Travel.cut_simple {a : V} {es : List (Edge V)} (h : Travel R a a es) : ∃ xs, SplitInto R es xs := by
  by_cases nil : es = []
  · subst es
    exact ⟨[],.refl _,by simp⟩
  by_cases nd : (es.map Prod.fst).Nodup
  · exact ⟨[es],by simp,fun ts m => (List.mem_singleton.mp m).symm ▸
      (show SimpleIn R es from ⟨a,h,nd,by cases es <;> simp_all⟩)⟩
  obtain ⟨u,p,q,r,eq,s,y,l,n,m⟩ := h.split_repeat nd
  have sizes : es.length = p.length + q.length + r.length := by
    rw [eq,List.length_append,List.length_append]
  obtain ⟨zs,left⟩ := Travel.cut_simple y
  obtain ⟨ws,right⟩ := Travel.cut_simple (s.join l)
  have w := left.merge right
  refine ⟨zs ++ ws,?_,w.2⟩
  rw [eq,List.append_assoc]
  exact (List.perm_append_comm_assoc p q r).trans w.1
termination_by es.length
decreasing_by all_goals simp_all only [List.length_append] <;> omega

theorem ClosedIn.refine_list (h : ClosedIn R xs) : ∃ ys, SplitInto R xs.flatten ys := by
  induction xs with
  | nil => exact ⟨[],.refl _,by simp⟩
  | cons es xs ih =>
    obtain ⟨a,w⟩ := h es List.mem_cons_self
    obtain ⟨s,t⟩ := w.cut_simple
    obtain ⟨u,v⟩ := ih (fun e m => h e (List.mem_cons_of_mem _ m))
    exact ⟨_,t.merge v⟩

theorem EndBalance.decompose (h : EndBalance es a a)
    (sub : ∀ i z, (i,z) ∈ es → R i z) : ∃ xs, SplitInto R es xs := by
  obtain ⟨path,closed,t,c,p⟩ := h.trails sub
  have all : ClosedIn R (path::closed) := by
    intro w m
    rcases List.mem_cons.mp m with rfl|v
    · exact ⟨_,t⟩
    exact c w v
  obtain ⟨ys,k⟩ := all.refine_list
  exact ⟨ys,p.trans k.1,k.2⟩

theorem SplitInto.total (h : SplitInto R es xs) (W : V → V → Int) :
    lineSum W es = (xs.map (lineSum W)).sum := by
  rw [show lineSum W es = lineSum W xs.flatten from Ten.perm_sum (h.1.map _)]
  clear h
  induction xs with
  | nil => rfl
  | cons e xs ih => rw [List.flatten_cons,line_join,ih,List.map_cons,List.sum_cons]

theorem SplitInto.some_hot (h : SplitInto R es xs) {W : V → V → Int}
    (pos : 0 < lineSum W es) : ∃ ts ∈ xs, SimpleIn R ts ∧ 0 < lineSum W ts := by
  rw [h.total W] at pos
  apply byContradiction
  intro no
  have nonpos (ys : List (List (Edge V))) (sub : ys ⊆ xs) :
      (ys.map (lineSum W)).sum ≤ 0 := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have m := sub List.mem_cons_self
      have k : ¬ 0 < lineSum W y := fun r => no ⟨y,m,h.2 _ m,r⟩
      have := ih (fun _ v => sub (List.mem_cons_of_mem _ v))
      rw [List.map_cons,List.sum_cons]
      omega
  exact (Int.not_lt.mpr (nonpos xs (fun _ h => h))) pos

end Xinghan.Joint
