import FifteenPivotControl

/-!
只留下一张未定的空盘。先把含它的线性式的平方简化成这个字母的平方。
-/
namespace Xinghan.Marked.Wide

open Q Pivot

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

theorem same_coefficient {e : S → Nat} (ls : List (List S))
    (h : ∀ i ∈ s, d i = e i) : coefficient s ls d = coefficient s ls e := by
  induction ls generalizing d e with
  | nil =>
    have q : s.all (fun i => decide (d i = 2)) = s.all (fun i => decide (e i = 2)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true,decide_eq_true_eq]
      exact ⟨fun a i k => (h i k).symm.trans (a i k),fun a i k => (h i k).trans (a i k)⟩
    rw [coefficient,coefficient,q]
  | cons l r ih =>
    rw [coefficient,coefficient]
    induction l with
    | nil => rfl
    | cons i l k =>
      rw [aggregate,aggregate,k]
      exact congrArg (fun v => v + _) (ih (d := raiseAt i d) (e := raiseAt i e)
        (fun j m => by simp only [raiseAt,h j m]))

theorem length_drop (z : d x = 0) (e : degreeZero (x::s) (l::k::ls) d) :
    degreeZero s (shed x ls) d := by
  rw [degreeZero,timesUsed,z,List.length_cons,List.length_cons,List.length_cons] at e
  rw [degreeZero,shed_keeps]
  omega

theorem single_square (f : x ∉ s) (n : s.Nodup) (c : Clean ls) (u : used (x::s) ls)
    (z : d x = 0) (e : degreeZero (x::s) ([x]::[x]::ls) d) :
    doubled (x::s) ([x]::[x]::ls) d = doubled s (shed x ls) d := by
  have v : used (x::s) ([x]::[x]::ls) := by
    intro r m
    rcases List.mem_cons.mp m with rfl|m
    · simp
    rcases List.mem_cons.mp m with rfl|m
    · simp
    exact u _ m
  rw [closed_coefficient _ (List.nodup_cons.mpr ⟨f,n⟩) _ v d e,
      closed_coefficient _ n _ (shed_used c u) d (length_drop z e)]
  simp only [coefficient,aggregate,add0]
  rw [skip_two c s (x := x) (d := raiseAt x (raiseAt x d)) (by simp [raiseAt,z])]
  exact same_coefficient _ (fun i m => by simp [raiseAt,show i ≠ x from fun h => f (h ▸ m)])


omit [DecidableEq S] in
theorem front_used (a : ∀ y ∈ l, y ∈ s) (u : used s ls) : used s (l::ls) := by
  intro r m
  rcases List.mem_cons.mp m with rfl|m
  · exact a
  exact u _ m

omit [DecidableEq S] in
theorem widen (x : S) (u : used s ls) : used (x::s) ls :=
  fun _ k _ m => List.mem_cons_of_mem _ (u _ k _ m)

theorem wide_square (f : x ∉ s) (n : s.Nodup) (c : Clean ls) (u : used (x::s) ls)
    (z : d x = 0) (o : ∀ i ∈ l, 0 < d i) (a : ∀ y ∈ l, y ∈ s)
    (e : degreeZero (x::s) ((x::l)::(x::l)::ls) d) :
    doubled (x::s) ((x::l)::(x::l)::ls) d = doubled s (shed x ls) d := by
  have h : gates ((x::l)::(x::l)::ls) =
      fun v => gates ([x]::[x]::ls) v + gates (l::l::ls) v := by
    funext v
    rw [square_raise,square_raise [x],square_raise,aggregate,aggregate,aggregate,add0]
  have v := front_used (l := l) (s := x::s) (fun _ m => List.mem_cons_of_mem _ (a _ m)) u
  have j := square_dark (List.nodup_cons.mpr ⟨f,n⟩) v (d := d) o
    (by simpa only [degreeZero,List.length_cons] using e)
  have k := single_square f n c u z (by simpa only [degreeZero,List.length_cons] using e)
  unfold doubled at j k ⊢
  rw [h,read_add,j,add0,k]

theorem row_sum (s : List S) (d : S → Nat) (l k : List S) (ls : List (List S)) :
    doubled s ((l++k)::ls) d = doubled s (l::ls) d + doubled s (k::ls) d := by
  have a : gates ((l++k)::ls) = fun c => gates (l::ls) c + gates (k::ls) c := by
    funext c
    simp only [gates,wire_join,spread]
  simp only [doubled,a,read_add]

theorem first_cancel (s : List S) (d : S → Nat) (l : List S) (ls : List (List S)) :
    doubled s (cancelSeeds l::ls) d = doubled s (l::ls) d := by
  have a : gates (cancelSeeds l::ls) = gates (l::ls) := by
    funext c
    rw [gates,cancel_wire,gates]
  rw [doubled,doubled,a]

end Xinghan.Marked.Wide
