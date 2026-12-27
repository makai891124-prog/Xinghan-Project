import ThirteenBoundaryRead

/-! 分量中可取任意切分。净负项能落到一个具体中心的净负项上。 -/

namespace Xinghan.Joint.Shore

open Xinghan.Joint.Stream Pulse
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

theorem split_draw (J M N : V → Prop) (x a b : V) (W : V → V → Int) :
    total (draw J M x a b) W =
    total (draw J (fun d => M d ∧ N d) x a b) W +
    total (draw J (fun d => M d ∧ ¬N d) x a b) W := by
  simp only [draw_value]
  grind only

theorem split_belt (fs : List (Face V)) (J M N : V → Prop) (W : V → V → Int) :
    total (belt fs J M) W = total (belt fs J (fun d => M d ∧ N d)) W +
      total (belt fs J (fun d => M d ∧ ¬N d)) W := by
  induction fs with
  | nil => rfl
  | cons t fs ih =>
    obtain ⟨a,b,c⟩ := t
    have := split_draw J M N a b c W
    have := split_draw J M N b c a W
    have := split_draw J M N c a b W
    simp only [belt_cons,arc,total_append]
    omega

theorem split_one (fs : List (Face V)) (J M : V → Prop) (u : V) (W : V → V → Int)
    (m : M u) : total (belt fs J M) W = total (belt fs J (fun d => d = u)) W +
      total (belt fs J (fun d => M d ∧ d ≠ u)) W := by
  have eq : (fun d => M d ∧ d = u) = (fun d => d = u) := by
    funext d
    exact propext ⟨fun p => p.2,fun p => ⟨p.symm ▸ m,p⟩⟩
  simpa only [eq] using split_belt fs J M (fun d => d = u) W

theorem pick_point (l : List V) (inside : ∀ u, J u → M u → u ∈ l)
    (t : total (belt fs J M) W < 0) :
    ∃ u, J u ∧ M u ∧ total (belt fs J (fun d => d = u)) W < 0 := by
  induction l generalizing M with
  | nil =>
    have e : belt fs J M = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      rintro ⟨a,b⟩ k
      obtain ⟨u,_,j,m,_⟩ := mem_belt.mp k
      exact List.not_mem_nil (inside u j m)
    rw [e] at t
    exact (Int.lt_irrefl 0 t).elim
  | cons a l ih =>
    by_cases h : J a ∧ M a
    · by_cases g : total (belt fs J (fun d => d = a)) W < 0
      · exact ⟨a,h.1,h.2,g⟩
      have b := split_one fs J M a W h.2
      obtain ⟨u,j,m,n⟩ := ih (M := fun d => M d ∧ d ≠ a)
        (fun u j k => (List.mem_cons.mp (inside _ j k.1)).resolve_left k.2) (by omega)
      exact ⟨u,j,m.1,n⟩
    exact ih (fun u j m => (List.mem_cons.mp (inside _ j m)).resolve_left
      (fun p => h (p ▸ (show J u ∧ M u from ⟨j,m⟩)))) t

end Xinghan.Joint.Shore
