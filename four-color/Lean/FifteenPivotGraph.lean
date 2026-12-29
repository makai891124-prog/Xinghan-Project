import FifteenPivotControl
import FifteenTwigExact

/-!
最大度三的简单圆盘图上，任意符合点数预算的表都可直接判读。任意留空集合都可询问。
-/
namespace Xinghan.Marked.Pivot

open Q

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

open Twig

variable {g : S → S → Bool}

omit [DecidableEq S] in
theorem edges_clean (g : S → S → Bool) (n : s.Nodup) : Clean (Twig.edges g s) := by
  induction s with
  | nil => intro _ m; contradiction
  | cons a s ih =>
    obtain ⟨f,q⟩ := List.nodup_cons.mp n
    intro r j
    rcases List.mem_append.mp j with k|k
    · obtain ⟨l,m,rfl⟩ := List.mem_map.mp k
      obtain ⟨i,b,rfl⟩ := List.mem_map.mp m
      have e : a ≠ i := fun p => f (p ▸ (near_mem.mp b).1)
      simp [e]
    exact ih q _ k

theorem hits_append (x : S) (ls gs : List (List S)) :
    hits x (ls++gs) = hits x ls + hits x gs := by
  induction ls with
  | nil => simp [hits]
  | cons a ls ih => rw [List.cons_append,hits,ih,hits,Nat.add_assoc]

theorem hits_absent (u : used s ls) (f : x ∉ s) : hits x ls = 0 := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    have k : x ∉ a := fun m => f (u a List.mem_cons_self x m)
    rw [hits,ite_eq_right k,ih (fun _ j => u _ (List.mem_cons_of_mem _ j))]

def rays (x : S) (l : List S) := (tips l).map fun r => x::r

theorem all_rays (x : S) (l : List S) : hits x (rays x l) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change hits x ([x,a]::rays x l) = _
    simp [hits,ih,Nat.add_comm]

theorem other_rays (m : y ≠ x) (n : l.Nodup) :
    hits y (rays x l) = if y ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [rays,tips,hits]
  | cons a l ih =>
    obtain ⟨f,b⟩ := List.nodup_cons.mp n
    change hits y ([x,a]::rays x l) = _
    by_cases e : y = a
    · subst a
      simp [hits,ih b,m,f]
    simp [hits,ih b,m,e]

theorem graph_hits (h : Simple g) (n : s.Nodup) (j : x ∈ s) :
    hits x (Twig.edges g s) = (near g x s).length := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    obtain ⟨f,b⟩ := List.nodup_cons.mp n
    change hits x (rays a (near g a s) ++ Twig.edges g s) = _
    rw [hits_append]
    rcases List.mem_cons.mp j with rfl|i
    · rw [all_rays,hits_absent (edges_used _ _) f,near_here h,Nat.add_zero]
    have e : x ≠ a := fun w => f (w ▸ i)
    rw [other_rays (l := near g a s) e (b.sublist List.filter_sublist),ih b i]
    by_cases v : g x a
    · rw [ite_eq_left (near_mem.mpr ⟨i,h.rev v⟩),near_pos v,List.length_cons,Nat.add_comm]
    rw [ite_eq_right (fun k => v (h.rev (near_mem.mp k).2)),near_neg v,Nat.zero_add]

theorem on_graph (h : Simple g) (n : s.Nodup) (thin : Twig.Thin g s)
    (deg : degreeZero s (Twig.edges g s) d) (cap : ∀ i ∈ s, d i ≤ 2) :
    checked s (Twig.edges g s) d = some (doubled s (Twig.edges g s) d) := by
  apply checked_iff.mpr
  refine ⟨⟨n,edges_clean _ n,edges_used _ _,deg,cap,?_⟩,rfl⟩
  intro i j _
  rw [graph_hits h n j]
  exact thin _ j

theorem graph_setup (h : Simple g) (n : s.Nodup) (thin : Twig.Thin g s)
    (p : (t++k).Perm s) : Setup t k (Twig.edges g s) := by
  have a := p.symm.nodup n
  refine ⟨a,edges_clean _ n,fun _ m i v => p.symm.subset (edges_used _ _ _ m i v),
    ready_safe (List.pairwise_append.mp a).1 ?_⟩
  intro i j
  have l := p.subset (List.mem_append_left _ j)
  rw [graph_hits h n l]
  exact thin _ l

end Xinghan.Marked.Pivot
