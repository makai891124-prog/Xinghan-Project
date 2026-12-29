import FifteenPivotSplit

/-!
一点变量选一行作主元。加到其余含该变量的行后，主元行必须选它。
-/
namespace Xinghan.Marked.Pivot

open Q

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

omit [DecidableEq S] in
theorem use_parts (u : used s ls) (v : used s gs) : used s (ls++gs) := by
  intro r i
  rcases List.mem_append.mp i with j|j
  · exact u _ j
  exact v _ j

omit [DecidableEq S] in
theorem clean_parts (u : Clean ls) (v : Clean gs) : Clean (ls++gs) := by
  intro r i
  rcases List.mem_append.mp i with j|j
  · exact u _ j
  exact v _ j

theorem single (f : x ∉ s) (u : used s (l::ls)) (e : d x = 1) :
    doubled (x::s) ((x::l)::ls) d = doubled s ls d := by
  have v : used s [l] := by
    intro r m
    obtain rfl := List.mem_singleton.mp m
    exact u _ List.mem_cons_self
  have w : used s ls := fun _ m => u _ (List.mem_cons_of_mem _ m)
  change doubled (x::s) (surround x [l] ls) d = _
  simp only [doubled,read,read_factor,surround_show f w v,step_scale,cupShift,e,
    show cubeRoot 2 = .b from rfl,exposed,mul1,one_exposed]

theorem sweep_one (f : x ∉ s) (n : s.Nodup) (u : used s (l::ls)) (v : used s gs)
    (pos : ∀ i ∈ x::s, 0 < d i) (e : d x = 1)
    (deg : degreeZero (x::s) (surround x (l::ls) gs) d) :
    doubled (x::s) (surround x (l::ls) gs) d = doubled s (mix l ls++gs) d := by
  have a := surround_used (x := x) v u
  have b : ∀ y ∈ x::l, 0 < d y := fun y m => pos y
    (List.cons_subset.mpr ⟨List.mem_cons_self,fun _ j =>
      List.mem_cons_of_mem _ (u _ List.mem_cons_self _ j)⟩ m)
  have m := mix_rows (l := x::l) (List.nodup_cons.mpr ⟨f,n⟩)
    (ls.map fun q => x::q) (ls := gs) a b deg
  rw [show surround x (l::ls) gs = (x::l)::((ls.map fun q => x::q) ++ gs) from rfl,m]
  have k : gates ((x::l)::(mix (x::l) (ls.map (fun q => x::q))++gs)) =
      gates ((x::l)::(mix l ls++gs)) := by
    funext c
    rw [gates,gates,mix_remove]
  rw [doubled,k]
  apply single f _ e
  intro q j
  rcases List.mem_cons.mp j with rfl|i
  · exact u _ List.mem_cons_self
  exact use_parts (mix_used u) v _ i

end Xinghan.Marked.Pivot
