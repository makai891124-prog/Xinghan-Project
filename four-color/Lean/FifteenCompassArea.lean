import FifteenCompassTours

/-!
双坐标的回返读数等于平移到同一个基点所得的二阶子式。重用上一节的逐项消元。
-/
namespace Xinghan.Marked.Compass

open Exchange DASMobius DASFoundations

variable {S : Type} {s : List S} {r a b c i j : S} {n : Nat}
variable {w v g : S → S → Bool} {f d : S → Bool}
variable {l : List (Layer S)}

theorem sum_alt (l : List (Layer S)) : Alt (sum l) := by
  refine ⟨fun i => ?_,sum_symm l⟩
  induction l with
  | nil => rfl
  | cons z l ih => rw [sum,pair_diag,ih]; rfl

def translate (r : S) (l : List (Layer S)) := change (fun _ => true) r l

theorem centered (q : Alt w) (r : S) :
    turn w r = trim (fun _ => true) r w := by
  funext i j
  rw [turn,q.symm j r,trim,pair,Bool.true_and,Bool.true_and]
  simp only [Bool.xor_left_comm,Bool.xor_comm]

theorem plane_shift (r : S) (u v : S → Bool) :
    turn (pair u v) r = pair (fun i => u i ^^ u r) (fun i => v i ^^ v r) := by
  have q : Alt (pair u v) := ⟨pair_diag u v,pair_symm u v⟩
  rw [centered q]
  funext i j
  rw [pair_tilt]
  rfl

theorem area_sum (r : S) (l : List (Layer S)) :
    turn (sum l) r = sum (translate r l) := by
  funext i j
  rw [centered (sum_alt l),translate,sum_change]

theorem translate_count (r : S) (l : List (Layer S)) :
    (translate r l).length = l.length := by simp [translate,change]

theorem fits_tours (h : Realizes s w l) : SameTours s w (sum l) := by
  apply all_tours
  exact ⟨fun _ => false,fun i m j n => by simp [reframe,h i m j n]⟩

theorem projected (q : Alt w) (a : r ∈ s) (h : SameTours s w (sum l)) :
    Realizes s (turn w r) (translate r l) := by
  intro i m j n
  rw [← area_sum]
  exact (all_iff q (sum_alt l) a).mp h i m j n

end Xinghan.Marked.Compass
