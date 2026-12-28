import FourteenFiveMomentResult

/-! 把要检验的边界与实际面表解开。任意边界试验都可共用同一张圆盘的行消元。 -/

namespace Xinghan.Joint.DiskDual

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


theorem lift (m : sheet G v Y fs) (u : ts ⊆ fs) (l : Forms.additive L)
    (a : Forms.vanishes J ts L) : ∃ P, Forms.represents J fs P L := by
  induction ts generalizing L with
  | nil =>
    refine ⟨fun _ _ => 0,fun _ _ _ _ => rfl,fun W r => ?_⟩
    have h := a W r (by intro _ t; contradiction)
    simp only [h,dot,Int.zero_mul,total_zero]
    rfl
  | cons f ts ih =>
    have t : ts ⊆ fs := fun _ i => u (List.mem_cons_of_mem _ i)
    by_cases h : Forms.vanishes J ts L
    · exact ih t l h
    obtain ⟨P,n⟩ := ih t (Forms.subtract l f) (Forms.erase l a h)
    have i := u (a := f) List.mem_cons_self
    refine ⟨fun x y => P x y + UnitCuts.hit (FaceCuts.singleton f) x y,?_,?_⟩
    · intro x y z c
      dsimp only
      rw [n.1 _ _ _ c,FaceCuts.same_hit (FaceCuts.one_region m i) c]
    intro W w
    rw [Forms.left_sum,Forms.one_row m i]
    have g := n.2 W w
    dsimp only at g
    omega

theorem whole (m : sheet G v Y fs) (l : Forms.additive L)
    (a : ∀ W, (∀ x y, W x y = -W y x) → works fs W → L W % 2 = 0) :
    ∃ P, constantOn fs P ∧ ∀ x y, L (unitEdge x y) % 2 =
      dot (fs.flatMap sides) P (unitEdge x y) % 2 := by
  have h : Forms.vanishes (fun _ => v) fs L :=
    fun W r => a W (fun x y => by have := r.1 x y; omega)
  obtain ⟨P,t,k⟩ := lift m (List.Subset.refl _) l h
  refine ⟨P,t,fun x y => k _ ⟨fun i j => by unfold unitEdge; omega,?_⟩⟩
  intro i j u
  have e : i = v ∧ j = v := by simpa [border] using u
  rw [e.1,e.2]
  simp [unitEdge]

end Xinghan.Joint.DiskDual
