import FourteenPairedEdgesLinear

/-! 不枚举角标的取值。沿实际边表逐项消去它们能检验的任意有限信息。 -/

namespace Xinghan.Joint.PairedEdges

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

open CornerSum (Weave)
variable {M : Weave R V fs D} {weight : R → R → Int}


theorem induction_step (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (h : unordered weight) (l₀ : List (Edge V))
    (r : ∀ x y, (x,y) ∈ D → value M weight x y ≠ 0 → (x,y) ∈ l₀) :
    total D (value M weight) % 2 = 0 := by
  induction l₀ generalizing weight with
  | nil =>
    have k : total D (value M weight) = 0 := by
      rw [← total_zero D]
      apply total_on
      intro x y e
      exact Classical.byContradiction fun t => List.not_mem_nil (r x y e t)
    rw [k]; rfl
  | cons e l ih =>
    obtain ⟨i,k⟩ := e
    let a := M.first i k
    let b := M.last i k
    have t : total D (value M (rest weight a b)) % 2 = 0 := by
      apply ih (shrink h a b)
      intro x y e g
      have f : ¬CornerSum.pair a b (M.first x y) (M.last x y) := by
        intro m
        simp [value,rest,m] at g
      have p : value M weight x y ≠ 0 := by simpa [value,rest,f] using g
      exact (List.mem_cons.mp (r x y e p)).resolve_left (by
        intro c
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj c
        exact f (.inl ⟨rfl,rfl⟩))
    rw [linear M h a b,Int.add_emod,t]
    by_cases n : a = b
    · simp [n,h.1]
    rw [Int.mul_emod,CornerSum.pairs M w j d u n]
    simp

theorem even (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (M : Weave R V fs D) (h : unordered weight) :
    total D (value M weight) % 2 = 0 :=
  induction_step w j d u h D (fun _ _ e _ => e)

noncomputable def apart (x y : R) := mark (x ≠ y)

theorem different (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (M : Weave R V fs D) :
    total D (fun x y => mark (M.first x y ≠ M.last x y)) % 2 = 0 := by
  apply even w j d u M (weight := apart)
  exact ⟨fun a => by simp [apart,mark],fun a b => by simp [apart,ne_comm]⟩

end Xinghan.Joint.PairedEdges
