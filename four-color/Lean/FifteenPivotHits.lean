import FifteenPivotLinear

/-!
未放点的变量，每个至多占三行。三行汇成一行，其余变量的行数不会增加。
-/
namespace Xinghan.Marked.Pivot

open Q

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

def hits (x : S) : List (List S) → Nat
  | [] => 0
  | l::ls => (if x ∈ l then 1 else 0) + hits x ls

def Ready (z : List S) (ls : List (List S)) := ∀ i ∈ z, hits i ls ≤ 3

theorem hits_left (x : S) (ls : List (List S)) :
    (isolate x ls).1.length = hits x ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    by_cases e : x ∈ l
    · simp [hits,isolate,e,ih,Nat.add_comm]
    simp [hits,isolate,e,ih]

theorem others (e : y ≠ x) (ls : List (List S)) :
    hits y (isolate x ls).1 + hits y (isolate x ls).2 = hits y ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [isolate]
    split
    · simp only [hits,List.mem_erase_of_ne e]
      omega
    simp only [hits]
    omega

theorem after_two (b : Ready (x::t) ls) (f : x ∉ t) :
    Ready t (isolate x ls).2 := by
  intro y j
  have h := others (x := x) (y := y) (fun k => f (k ▸ j)) ls
  have m := b y (List.mem_cons_of_mem _ j)
  omega

theorem joined_bound (a b c : List S) (y : S) (gs : List (List S)) :
    hits y (cancelSeeds (a++b++c)::gs) ≤ hits y [a,b,c] + hits y gs := by
  simp only [hits]
  split
  next h =>
    have j := cancel_sub h
    simp only [List.mem_append] at j
    rcases j with (j|j)|j <;> rw [ite_eq_left j] <;> omega
  omega

theorem after_three (b : Ready (x::t) ls) (f : x ∉ t) {a p q : List S}
    (i : (isolate x ls).1 = [a,p,q]) :
    Ready t (cancelSeeds (a++p++q)::(isolate x ls).2) := by
  intro y j
  have h := others (x := x) (y := y) (fun k => f (k ▸ j)) ls
  rw [i] at h
  exact Nat.le_trans (joined_bound _ _ _ y _) (h ▸ b y (List.mem_cons_of_mem _ j))

theorem join_used {a p q : List S} (u : used s [a,p,q]) (v : used s ls) :
    used s (cancelSeeds (a++p++q)::ls) := by
  intro l m
  rcases List.mem_cons.mp m with rfl|j
  · intro y k
    have w := cancel_sub k
    simp only [List.mem_append] at w
    rcases w with (w|w)|w
    · exact u a (by simp) y w
    · exact u p (by simp) y w
    exact u q (by simp) y w
  exact v l j

theorem join_clean (a : List S) (c : Clean ls) : Clean (cancelSeeds a::ls) := by
  intro l m
  rcases List.mem_cons.mp m with rfl|j
  · exact nodup_cancel _
  exact c l j

end Xinghan.Marked.Pivot
