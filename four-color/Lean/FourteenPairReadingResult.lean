import FourteenPairReadingCount

/-! 在任意一条真实边上，双点筛的系数符号相反，大小恰为总量的三分之一。非邻点还可测出能否复用。 -/

namespace Xinghan.Joint.PairReading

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

open IndependentFields (shift translate)
variable {χ : (V → Bool) → Int} {F : (V → Bool) → Int}

open Probes (character weighted coefficient)
open TriangleMass (tight number)
open Chambers (net)
open AdjacencySum (presents)
variable {B : (V → Bool) → (V → Bool) → Int}


theorem nn (s : List V) (E : List (Edge V)) (x y : V) : 0 ≤ together s E x y :=
  SignedSum.nn fun _ _ => SignedSum.nn fun _ _ => Int.mul_nonneg (marked _) (marked _)

theorem lower (a : Supports G s) (m : net G) (u : tight G s) (j : presents G E)
    (x y : V) : -Z s E ≤ 3 * coefficient s E (read x y) := by
  have h : 0 ≤ 3 * coefficient s E (read x y) + Z s E := by
    apply Int.le_of_mul_le_mul_left (a := 4 ^ s.length) _ (Int.pow_pos (by decide))
    rw [Int.mul_zero,together_count a m u j]
    exact Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide)))
      (Int.mul_nonneg (by decide) (nn _ _ _ _))
  omega

theorem edge (a : Supports G s) (m : net G) (u : tight G s) (j : presents G E)
    (e : G.edge x y) : 3 * coefficient s E (read x y) = -Z s E := by
  have h : together s E x y = 0 := by
    apply SignedSum.zero
    intro p _
    apply SignedSum.zero
    intro q _
    by_cases k : proper E p q
    · simp [mark,(AdjacencySum.proper_iff j).mp k x y e]
    · simp [mark,k]
  have r := together_count a m u j x y
  rw [h,Int.mul_zero,Int.mul_zero] at r
  have k := (Int.mul_eq_zero.mp r).resolve_left
    (Int.ne_of_gt (Int.pow_pos (by decide)))
  omega

theorem test (w : Completion.scene G s v Y fs) (j : presents G E)
    (e : G.edge x y) : DoubleUse G v ↔ coefficient s E (read x y) < 0 := by
  have t : tight G s := by
    intro x h
    obtain ⟨y,i,_⟩ := w.large x h v v
    exact ⟨y,i⟩
  have h := edge w.supp (Chambers.network w) t j e
  rw [double_iff w.wheel.rim rfl,AdjacencySum.graph w.supp j]
  omega

end Xinghan.Joint.PairReading
