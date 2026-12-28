import ThirteenStitchedResult

/-! 同一分组上，一个能出现的颜色至少占一半。将这一界沿单射且满的时间读数拉回同一批出发行。 -/

namespace Xinghan.Joint.MassClock

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Completion (tones separate)
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.Shadow (Ink Seat Chart)
open Xinghan.Fixed (pos lanePin Good Wheel)
open Xinghan.BitFiber
open Xinghan.Flux (Surface)
variable {Y Z : Seat → V} {α β γ δ η θ ι : V → Color} {ts : List (Face V)} {o : Seat}
open Xinghan.Joint.Relay
open Xinghan.Joint.Completion (real_difference differ)
variable {p : Panel G v Y l tones α} {q : Panel G v Y l tones β}
variable {bad : ¬DoubleUse G v}

open Xinghan.Joint.Views (copy_inside copy_keeps)
open Xinghan.Joint.Windows (film role stillD stillMask incompatible)
variable {n : Nat}

open Xinghan.Joint.Flights
open Xinghan.Joint.Fourteen (gap off)
variable {X : Nat → V → Color}

open Xinghan.Joint.WindowTen (same run exchange first_ten)

open Xinghan.Joint.Offset (Tape)

open Xinghan.Joint.RootClock (tape at_n root_ink mark stable)
open Xinghan.Joint.Overlaps (returned along)
variable {Z' : Nat → V → Color}

open Xinghan.Joint.Stitched (witness aligned force changed alike line_up)
variable {D₀ D₁ D₂ : List (V → Color)}

variable {U : Type} {L₀ : List U} {f g : U → V → Color}

theorem large_read (p : Panel G v Y l tones α) (z : L₀.map f |>.Perm p.space)
    (m : β ∈ p.space) (x : V) :
    L₀.length ≤ 2 * (L₀.filter fun u => decide (f u x = β x)).length := by
  obtain ⟨σ,rfl⟩ := p.space_code m
  obtain ⟨M,d,s,b,h⟩ := p.large_slice σ x
  let test := fun a : V → Color => decide (a x = p.start σ x)
  have k : M ⊆ p.space.filter test := fun {a} e =>
    List.mem_filter.mpr ⟨s e,decide_eq_true (h a e)⟩
  have a := d.length_le_of_subset k
  have w := (z.filter test).length_eq
  rw [List.filter_map,List.length_map] at w
  have r := z.length_eq
  rw [List.length_map] at r
  change L₀.length ≤ 2 * (L₀.filter (test ∘ f)).length
  omega

theorem room (nd : L₀.Nodup) (p q : U → Bool)
    (a : L₀.length ≤ 2 * (L₀.filter p).length) (b : L₀.length ≤ 2 * (L₀.filter q).length)
    (d : ∀ i ∈ L₀, p i = true → q i ≠ true)
    (u : U) (m : u ∈ L₀) (h : p u ≠ true) (k : q u ≠ true) : False := by
  have e : (u :: (L₀.filter p ++ L₀.filter q)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨nd.filter _,nd.filter _,?_⟩⟩
    · simp [h,k]
    intro i hi j hj eq
    subst j
    exact d i (List.mem_filter.mp hi).1 (List.mem_filter.mp hi).2 (List.mem_filter.mp hj).2
  have s : u :: (L₀.filter p ++ L₀.filter q) ⊆ L₀ := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|t
    · exact m
    exact (List.mem_append.mp t).elim (fun r => (List.mem_filter.mp r).1)
      (fun r => (List.mem_filter.mp r).1)
  have v := e.length_le_of_subset s
  rw [List.length_cons,List.length_append] at v
  omega

end Xinghan.Joint.MassClock
