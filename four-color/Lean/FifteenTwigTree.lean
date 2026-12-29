import FifteenTwigStep

/-!
树上不放点。三边都接到树上的顶点放一个点。余图沿用原标记。
-/
namespace Xinghan.Marked.Twig

open Q

variable {S : Type} {g : S → S → Bool} {x y z p q : S} {t v s r : List S}

theorem split_three (h : Simple g) (cu : Cubic g (t.reverse ++ x::s)) :
    (near g x t).length + (near g x s).length = 3 := by
  have m := cu x (by simp)
  rw [near_app,List.length_append,near_perm g x (List.reverse_perm _),near_here h] at m
  exact m

theorem dots_append (t s : List S) (d : S → Nat) :
    timesUsed (t++s) d = timesUsed t d + timesUsed s d := by
  induction t with
  | nil => simp [timesUsed]
  | cons a t ih => rw [List.cons_append,timesUsed,timesUsed,ih,Nat.add_assoc]

theorem dots_zero {d : S → Nat} (e : ∀ i ∈ t, d i = 0) : timesUsed t d = 0 := by
  induction t with
  | nil => rfl
  | cons a t ih => rw [timesUsed,e _ List.mem_cons_self,
      ih (fun i m => e _ (List.mem_cons_of_mem _ m)),Nat.zero_add]

variable [DecidableEq S]

theorem tree_step (h : Simple g) (w : Sapling g t) (n : (t.reverse++s).Nodup)
    (cu : Cubic g (t.reverse++s)) {d : S → Nat} (z : ∀ i ∈ t, d i = 0) :
    doubled (t.reverse++s) (edges g (t.reverse++s)) d =
      doubled s (front g t s :: edges g s) d ∧
    (edges g (t.reverse++s)).length = 2*t.length + 1 + (edges g s).length := by
  induction w generalizing s with
  | root a =>
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append] at n cu ⊢
    have m := cu a List.mem_cons_self
    rw [near_here h] at m
    exact ⟨start_tree _ (List.nodup_cons.mp n).1 m (z _ List.mem_cons_self),
      by rw [edges_len,m]; rfl⟩
  | @add a l old fresh back ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at n cu ⊢
    obtain ⟨k,f⟩ := ih n cu (fun i j => z _ (List.mem_cons_of_mem _ j))
    have fx := (List.nodup_cons.mp (List.pairwise_append.mp n).2.1).1
    have m := split_three h cu
    have two : (near g a s).length = 2 := by omega
    refine ⟨k.trans (grow_tree h fx back two (z _ List.mem_cons_self)),?_⟩
    rw [f,edges_len,two,List.length_cons]
    omega

theorem block_step (h : Simple g) (w : Sapling g t)
    (n : (t.reverse ++ x::s).Nodup) (cu : Cubic g (t.reverse ++ x::s))
    (m : (near g x t).length = 3) {d : S → Nat} (z : ∀ i ∈ t, d i = 0) (dot : d x = 1) :
    doubled (t.reverse ++ x::s) (edges g (t.reverse ++ x::s)) d =
      doubled s (edges g s) d ∧
    (edges g (t.reverse ++ x::s)).length = 2*t.length + 1 + (edges g s).length := by
  obtain ⟨k,f⟩ := tree_step h w n cu z
  have fx := (List.nodup_cons.mp (List.pairwise_append.mp n).2.1).1
  have cnt := split_three h cu
  have none : (near g x s).length = 0 := by omega
  rw [edges_len,none,Nat.zero_add] at f
  exact ⟨k.trans (shut_tree h fx m none dot),f⟩

def place (t : List S) (x : S) (d : S → Nat) (i : S) :=
  if i ∈ t then 0 else if i = x then 1 else d i

theorem place_live (h : Simple g) (w : Sapling g t)
    (n : (t.reverse ++ x::s).Nodup) (cu : Cubic g (t.reverse ++ x::s))
    (m : (near g x t).length = 3) {d : S → Nat} (o : LiveFilm s (edges g s) d) :
    LiveFilm (t.reverse ++ x::s) (edges g (t.reverse ++ x::s)) (place t x d) := by
  obtain ⟨_,_,deg,live⟩ := o
  obtain ⟨_,v,b⟩ := List.pairwise_append.mp n
  have fresh : ∀ i ∈ x::s, i ∉ t :=
    fun i j k => b i (List.mem_reverse.mpr k) i j rfl
  have dot : place t x d x = 1 := by simp [place,fresh x List.mem_cons_self]
  have z : ∀ i ∈ t, place t x d i = 0 := fun i j => by simp [place,j]
  have equal : ∀ i ∈ s, place t x d i = d i := by
    intro i j
    have e : i ≠ x := fun y => (List.nodup_cons.mp v).1 (y ▸ j)
    simp [place,e,fresh i (List.mem_cons_of_mem _ j)]
  obtain ⟨k,f⟩ := block_step h w n cu m z dot
  refine ⟨n,edges_used _ _,?_,?_⟩
  · rw [degreeZero,f,dots_append,dots_zero (fun _ l => z _ (List.mem_reverse.mp l)),
        timesUsed,dot,uses_match _ equal,List.length_append,List.length_reverse,List.length_cons]
    rw [degreeZero] at deg
    omega
  rw [k,← live,doubled,doubled]
  apply read_congr
  intro i j
  rw [cupShift,cupShift,equal _ j]

end Xinghan.Marked.Twig
