import FifteenTwigOrder

/-!
已经有点的变量再出现两次就超出目标。特征二中线性式的平方只留下这些超额项。
-/
namespace Xinghan.Marked.Pivot

open Q

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

omit [DecidableEq S] in
theorem aggregate_zero {A : Type} (l : List S) (f : S → A → Q) (r : A)
    (h : ∀ i ∈ l, f i r = 0) : aggregate l f r = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [aggregate,h _ List.mem_cons_self,zero_add,
      ih (fun j m => h _ (List.mem_cons_of_mem _ m))]

theorem raised_ge (d : S → Nat) (x y : S) : d y ≤ raiseAt x d y := by
  unfold raiseAt
  split <;> omega

theorem above (i : x ∈ s) (k : 2 < d x) (ls : List (List S)) :
    coefficient s ls d = 0 := by
  induction ls generalizing d with
  | nil =>
    rw [coefficient]
    refine ite_eq_right ?_
    intro h
    have e : d x = 2 := of_decide_eq_true (List.all_eq_true.mp h x i)
    omega
  | cons a r ih =>
    rw [coefficient]
    exact aggregate_zero _ _ _ (fun j _ => ih (Nat.lt_of_lt_of_le k (raised_ge d j x)))

omit [DecidableEq S] in
theorem wire_square (p : List S) (c : S → P) :
    wire p c * wire p c = aggregate p (fun i a => exp (a i) * exp (a i)) c := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    rw [wire,splash,spread,spread,prodQ (wire p c),assocQ,← assocQ (exp _ * wire _ _),
      doubleQ,zero_add,ih,aggregate]

omit [DecidableEq S] in
theorem square_raise (p : List S) (r : List (List S)) (c : S → P) :
    gates (p::p::r) c = aggregate p (fun i a => gates ([i]::[i]::r) a) c := by
  rw [gates,gates,← massoc,wire_square]
  induction p with
  | nil => rfl
  | cons i p ih =>
    rw [aggregate,spread,ih,aggregate,gates,gates,wire,wire,add0,massoc]

theorem sum_dark (s : List S) (p : List S) (f : S → Row S) (w : S → P)
    (e : ∀ i ∈ p, read s (f i) w = 0) :
    read s (aggregate p f) w = 0 := by
  induction p with
  | nil => exact read_zero _ _
  | cons i p ih =>
    change read s (fun c => f i c + aggregate p f c) w = _
    rw [read_add,e _ List.mem_cons_self,zero_add,
      ih (fun j m => e _ (List.mem_cons_of_mem _ m))]

omit [DecidableEq S] in
theorem twice_used (k : used s (l::ls)) (e : t ⊆ s) :
    used s (t::t::ls) := by
  intro a j
  simp only [List.mem_cons] at j
  rcases j with rfl|rfl|m
  · exact fun _ i => e i
  · exact fun _ i => e i
  exact k _ (List.mem_cons_of_mem _ m)

theorem square_dark (n : s.Nodup) (u : used s (l::ls))
    (pos : ∀ y ∈ l, 0 < d y) (deg : degreeZero s (l::l::ls) d) :
    doubled s (l::l::ls) d = 0 := by
  rw [doubled,show gates (l::l::ls) = aggregate l (fun i a => gates ([i]::[i]::ls) a)
    from funext (square_raise l ls)]
  apply sum_dark
  intro i m
  have j := u _ List.mem_cons_self _ m
  have t := twice_used u (show [i] ⊆ s by simp [j])
  have g : degreeZero s ([i]::[i]::ls) d := by
    simpa only [degreeZero,List.length_cons] using deg
  change doubled s ([i]::[i]::ls) d = 0
  rw [closed_coefficient s n _ t d g]
  simp only [coefficient,aggregate,add0]
  apply above j
  have b := pos i m
  simp [raiseAt]
  omega

end Xinghan.Marked.Pivot
