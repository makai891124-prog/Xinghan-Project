import FourteenCornerSumIntegral

/-! 同一个角标系统的任意两份重读在选中边上正交。用两盏只认单个名字的灯，便能数出指定的一对。 -/

namespace Xinghan.Joint.CornerSum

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

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

open AdjacencySum (simple link)
variable {r : V → Bool} {f₀ g₀ : V → Int}

open KernelMatrix (A)
open AdjacencySum (presents)
open StripFlow (sheet)
open Xinghan.Joint.Forms (constantOn dot probe)
open Xinghan.Joint.BinaryRows (works)
variable {P T : V → V → Int} {L : (V → V → Int) → Int} {J : Seat → V}

open DiskDual (diff)
variable {I R : Type} {z₀ : R} {F : V → V → R} {u₀ : V → I → Bool}
  {B C : V → R → Int} {g h : (I → Bool) → Int}

variable (C₀ : Weave R V fs D) (f₁ g₁ : R → Int)


theorem orthogonal (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) :
    total D (fun x y => along C₀ f₁ x y * along C₀ g₁ x y) % 2 = 0 := by
  obtain ⟨p,t⟩ := DiskDual.flat_bit (StripFlow.underlying w) (skew C₀ g₁) (flat C₀ g₁)
  have k := conserved C₀ f₁ w j d u (fun x => one (p x))
  refine Eq.trans (ParityMarks.total_mod (U := fun x y =>
    along C₀ f₁ x y * (one (p x) + one (p y))) ?_) (by rw [k]; rfl)
  intro x y m
  have h := t x y ((j x y).mp (.inl (u.subset m)))
  unfold DiskDual.diff at h
  rw [Int.mul_emod,Int.mul_emod _ (one (p x) + one (p y))]
  rw [show along C₀ g₁ x y % 2 = (one (p x) + one (p y)) % 2 by omega]

def pair (a b x y : R) := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

noncomputable def lamp (a x : R) := mark (x = a)

theorem two_lamps {a b : R} (n : a ≠ b) (x y : R) :
    (lamp a x - lamp a y) * (lamp b x - lamp b y) = -mark (pair a b x y) := by
  simp only [lamp,mark,pair]
  grind

theorem pairs (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) {a b : R} (n : a ≠ b) :
    total D (fun x y => mark (pair a b (C₀.first x y) (C₀.last x y))) % 2 = 0 := by
  have h := orthogonal C₀ (lamp a) (lamp b) w j d u
  simp only [along,two_lamps n] at h
  have r (T : V → V → Int) : total D (fun x y => -T x y) = -total D T := by
    simpa only [Int.zero_sub,total_zero] using total_sub D (fun _ _ => 0) T
  rw [r] at h
  omega

end Xinghan.Joint.CornerSum
