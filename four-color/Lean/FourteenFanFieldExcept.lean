import FourteenFanFieldReach

/-! 单个带重读数的总和。每个出现位置只计一次，得到整数等式。 -/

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


theorem focus (nd : D.Nodup) (m : (a,b) ∈ D)
    (h : ∀ x y, (x,y) ∈ D → (x,y) ≠ (a,b) → W x y = 0) :
    total D W = W a b := by
  induction D with
  | nil => simp at m
  | cons f D ih =>
    obtain ⟨x,y⟩ := f
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    have r i j (e : (i,j) ∈ D) := h _ _ (List.mem_cons_of_mem _ e)
    rw [total_cons]
    rcases List.mem_cons.mp m with e|e
    · cases e
      have k : total D W = 0 := by
        rw [← total_zero D]
        apply total_on
        intro i j t
        exact r i j t (by intro f; cases f; exact no t)
      rw [k,Int.add_zero]
    rw [ih rest e r,h _ _ (by simp) (by intro f; cases f; exact no e),Int.zero_add]

theorem total_dvd (h : ∀ a b, (a,b) ∈ D → k ∣ W a b) : k ∣ total D W := by
  induction D with
  | nil => exact Int.dvd_zero _
  | cons f D ih =>
    obtain ⟨a,b⟩ := f
    rw [total_cons]
    exact Int.dvd_add (h _ _ (by simp)) (ih fun i j e => h _ _ (List.mem_cons_of_mem _ e))

theorem potential_except (m : Completion.scene G s v Y fs) {r : V}
    (e : (cut G v).edge x r)
    (t : ∀ p : V → Int, (∀ y, p y ≤ p r) → total (linkTable fs x) (gradient p) ≤ 0)
    (W : V → V → Int) :
    ∃ p, ∀ a b, (a,b) ∈ linkTable fs x → b ≠ r → W a b = gradient p a b := by
  let D := linkTable fs x
  let p (a : V) := if h : reached D W r a then h.choose else 0
  have atEnd {a : V} (u : (cut G v).edge x a) : trace D W r a (p a) := by
    have f : reached D W r a := all_reached m e t W u
    rw [show p a = f.choose by simp [p,f]]
    exact f.choose_spec
  refine ⟨p,?_⟩
  intro i j f n
  obtain ⟨a,_,b⟩ := tri_edges m.shortest.1.1 (mem_table.mp f)
  have u := unique (single_at m x) (.step (atEnd a) f n) (atEnd ((cut G v).symm b))
  unfold gradient
  omega

end Xinghan.Joint.FanField
