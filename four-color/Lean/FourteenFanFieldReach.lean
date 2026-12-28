import FourteenFanFieldTrace

/-! 只沿面给出的方向走。可达指示函数逐边不降，总增量非正，故连通邻点全部可达。 -/

namespace Xinghan.Joint.FanField

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
variable {p q : V → Int}


theorem nonneg (h : ∀ a b, (a,b) ∈ D → 0 ≤ W a b) : 0 ≤ total D W := by
  induction D with
  | nil => exact Int.le_refl 0
  | cons f D ih =>
    obtain ⟨a,b⟩ := f
    rw [total_cons]
    exact Int.add_nonneg (h _ _ (by simp)) (ih fun i j e => h _ _ (List.mem_cons_of_mem _ e))

theorem rigid (h : ∀ a b, (a,b) ∈ D → 0 ≤ W a b) (t : total D W ≤ 0)
    (e : (a,b) ∈ D) : W a b = 0 := by
  induction D with
  | nil => simp at e
  | cons f D ih =>
    obtain ⟨i,j⟩ := f
    have s := h i j (by simp)
    have u : ∀ a b, (a,b) ∈ D → 0 ≤ W a b := fun i j e => h _ _ (List.mem_cons_of_mem _ e)
    rw [total_cons] at t
    rcases List.mem_cons.mp e with e|e
    · cases e
      have := nonneg u
      omega
    exact ih u (by omega) e

def reached (D : List (Edge V)) (W : V → V → Int) (r b : V) := ∃ n, trace D W r b n

theorem all_reached (m : Completion.scene G s v Y fs) {r : V}
    (e : (cut G v).edge x r)
    (t : ∀ p : V → Int, (∀ y, p y ≤ p r) → total (linkTable fs x) (gradient p) ≤ 0)
    (W : V → V → Int) (u : (cut G v).edge x a) : reached (linkTable fs x) W r a := by
  let R := reached (linkTable fs x) W r
  let p := fun y => if R y then (1:Int) else 0
  have init : R r := ⟨0,.start⟩
  have h : ∀ a b, (a,b) ∈ linkTable fs x → 0 ≤ gradient p a b := by
    intro i j f
    have step : R i → R j := by
      rintro ⟨n,w⟩
      by_cases b : j = r
      · exact b.symm ▸ init
      exact ⟨_,.step w f b⟩
    unfold gradient p
    grind only
  have z {i j : V} (g : (i,j) ∈ linkTable fs x) := rigid h (t p (by intro y; unfold p; grind only)) g
  apply Classical.byContradiction
  intro no
  obtain ⟨i,j,b,d,f⟩ := m.links x R ⟨r,e,init⟩ ⟨a,u,no⟩
  rcases f with f|f
  · have q := z (mem_table.mpr (rotate f))
    simp [gradient,p,b,d] at q
  have q := z (mem_table.mpr (rotate (rotate f)))
  simp [gradient,p,b,d] at q

end Xinghan.Joint.FanField
