import FourteenPiecesTone

/-! 取相隔两席的两个真实实现，先在相同面上读到所需的两零。相反面仍有非零边界贡献。 -/

namespace Xinghan.Joint.Pieces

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

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}
open Xinghan.Joint.RimSignal
variable {r t : Int}
open Xinghan.Joint.Winding
open Xinghan.Joint.TripleField
open Xinghan.Joint.Clusters (part)
variable {A B C : V → V → V → Prop} {θ : V → V → V → Int}

def values (Q : Seat → Int) (o : Seat) (a b c d e : Int) :=
  Q o = a ∧ Q (next o) = b ∧ Q (next (next o)) = c ∧
  Q (next (next (next o))) = d ∧ Q (next (next (next (next o)))) = e

theorem read_parts (a : balanced Y fs σ) (b : balanced Y fs τ)
    (u : wave (rim Y fs σ) o (-1)) (w : wave (rim Y fs τ) (next (next o)) (-1)) :
    values (rim Y fs (keep σ τ)) o 2 2 2 0 0 ∧
    values (rim Y fs (gap σ τ)) o 1 0 2 1 2 := by
  obtain ⟨_,p,q,r,s,t⟩ := u
  obtain ⟨_,e,f,g,h,i⟩ := w
  rw [Shadow.cycle] at h
  rw [Shadow.cycle] at i
  have x (j : Seat) : rim Y fs (gap σ τ) j =
      (rim Y fs τ j - rim Y fs σ j)%3 := gap_q a b _
  have y (j : Seat) : rim Y fs (keep σ τ) j =
      (-rim Y fs σ j - rim Y fs τ j)%3 := keep_q a b _
  simp only [values,x,y,p,q,r,s,t,e,f,g,h,i]
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

theorem first_partial (q : values Q o 2 2 2 0 0) :
    gates Q ∧ winding Q = -1 := by
  obtain ⟨a,b,c,d,e⟩ := q
  refine ⟨⟨_,d,e⟩,?_⟩
  rw [winding,steps,at_start _ o,a,b,c,d,e]
  rfl

theorem second_partial (q : values Q o 1 0 2 1 2) : winding Q = 0 := by
  obtain ⟨a,b,c,d,e⟩ := q
  rw [winding,steps,at_start _ o,a,b,c,d,e]
  rfl

theorem start (m : Completion.scene G s v Y fs) (o : Seat) :
    ∃ A σ τ, piece Y fs A σ ∧ piece Y fs (rest A) τ ∧
      values (rim Y fs σ) o 2 2 2 0 0 ∧ values (rim Y fs τ) o 1 0 2 1 2 := by
  obtain ⟨σ,a,u⟩ := get_wave m o
  obtain ⟨τ,b,w⟩ := get_wave m (next (next o))
  obtain ⟨r,t⟩ := split a b
  exact ⟨_,_,_,t,r.rest_rest,read_parts a b u w⟩

end Xinghan.Joint.Pieces
