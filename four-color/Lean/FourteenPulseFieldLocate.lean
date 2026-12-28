import FourteenPulseFieldWindow

/-! 三角面抵消把边界整数十送到一个真实窗口。至少有一处四个颜色都不占严格多数。可把它定位到一个非平坦面，而非任选的远边。 -/

namespace Xinghan.Joint.PulseField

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

open Xinghan.Fixed (Wheel pos)
open Xinghan.Shadow (atSeat next)
open Xinghan.Ten (Time Stamp outer recent Sparse Pair Triangle winding integer_lift)
open Xinghan.Flux (surface_iff)
open SquareTurn (compatible)
open Chambers (tri)
open TwinField (patch)
open TwinNumbers (beyond)
open OuterKernel (trace)
open RimPhase (state fringe phase roll tick track rooted)
open PhaseSteps (code wheel onward five_tick)
open SignedSum (acc mark change exchange marked)
open PhaseMass (mass)
open Xinghan.Fixed (switchCube cube_nodup)
variable {p q r t : V → Bool} {Z : Seat → V} {ρ τ : Seat → Bool}
  {i₁ i₂ : Seat} {i₀ j₀ : Time} {c₁ c₂ : Color} {N : Int}
  {A : Time → V → Color → Int} {f : Face V}

noncomputable def turnSum (A : Time → V → Color → Int) (N : Int) (x y z : V) :=
  winding (heavy A N x) (heavy A N y) + winding (heavy A N y) (heavy A N z) +
    winding (heavy A N z) (heavy A N x)

theorem crooked (a : table G Y N A) (h : Surface G.edge Y fs) :
    ∃ f ∈ fs, turnSum A N f.1 f.2.1 f.2.2 ≠ 0 := by
  refine Classical.byContradiction fun u => ?_
  let W := fun e : Edge V => winding (heavy A N e.1) (heavy A N e.2)
  have z := Ten.sum_faces W fs (fun f m => Classical.byContradiction (fun k => u ⟨f,m,k⟩))
  obtain ⟨E,k⟩ := h.2
  have s : ∀ x y, W (x,y) = -W (y,x) := fun _ _ => integer_lift.skew _ _
  rw [Ten.perm_sum (k.map W),List.map_append,List.sum_append,List.map_append,List.sum_append,
    Ten.sum_opposite W s] at z
  have q : ((border Y).map W).sum = 10 := integer_lift.outer_ten (heavy A N) (rim a)
  omega

theorem spread (a : table G Y N A) (e : G.edge x y)
    (u : quiet A N i₀ x) (v : quiet A N i₀ y) :
    splitAt A N i₀ x ∨ splitAt A N i₀ y := by
  have g := a.separate i₀ _ _ e cA
  have step (w : V) (t : quiet A N i₀ w) (h : 2 * A i₀ w cA ≤ N) : splitAt A N i₀ w := by
    intro c
    rcases colors c with rfl|rfl|rfl|rfl
    · exact h
    · exact t.1
    · exact t.2.1
    exact t.2.2
  by_cases k : 2 * A i₀ x cA ≤ N
  · exact Or.inl (step _ u k)
  exact Or.inr (step _ v (by omega))

def lost (A : Time → V → Color → Int) (N : Int) (x y : V) :=
  ∃ i, quiet A N i x ∧ quiet A N i y ∧ (splitAt A N i x ∨ splitAt A N i y)

theorem full (a : table G Y N A) (e : G.edge x y) (d : ¬ lost A N x y) :
    Pair (heavy A N x) (heavy A N y) :=
  pair a e fun i ⟨u,v⟩ => d ⟨i,u,v,spread a e u v⟩

theorem locate (a : table G Y N A) (b : tri G x y z) (h : turnSum A N x y z ≠ 0) :
    lost A N x y ∨ lost A N y z ∨ lost A N z x := by
  refine Classical.byContradiction fun u => h ?_
  exact integer_lift.flat _ _ _ ⟨sparse a x,sparse a y,sparse a z,
    full a b.1 (fun k => u (.inl k)),full a b.2.1 (fun k => u (.inr (.inl k))),
    full a b.2.2 (fun k => u (.inr (.inr k)))⟩

end Xinghan.Joint.PulseField
