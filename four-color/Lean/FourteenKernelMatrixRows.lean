import FourteenTriangleMassResult

/-! 无向边只出现一次时，端点求和就是普通的对称零对角邻接矩阵作用。 -/

namespace Xinghan.Joint.KernelMatrix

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


noncomputable def A (D : List (Edge V)) (x y : V) := mark (link D x y)

theorem symm (D : List (Edge V)) (x y : V) : A D x y = A D y x := by
  simp only [A,link,or_comm]

theorem diag (d : simple D) (x : V) : A D x x = 0 := by
  have h : (x,x) ∉ D := fun m => d.2 x x m m
  simp [A,link,h,mark]

theorem binary (D : List (Edge V)) (x y : V) : A D x y = 0 ∨ A D x y = 1 := by
  unfold A mark
  split <;> simp

theorem at_one : A D x y = 1 ↔ link D x y := by
  unfold A mark
  split <;> simp [*]

theorem head (d : simple ((a,b)::D)) :
    a ≠ b ∧ (a,b) ∉ D ∧ (b,a) ∉ D ∧ simple D := by
  have h := d.2 a b List.mem_cons_self
  exact ⟨fun w => h (by rw [w]; exact List.mem_cons_self),
    (List.nodup_cons.mp d.1).1,fun e => h (List.mem_cons_of_mem _ e),
    AdjacencySum.sub d ((List.Sublist.refl _).cons _)⟩

theorem step (d : simple ((a,b)::D)) (x y : V) :
    A ((a,b)::D) x y =
      mark (x = a) * mark (y = b) + mark (x = b) * mark (y = a) + A D x y := by
  obtain ⟨n,r,t,_⟩ := head d
  simp only [A,link,List.mem_cons,Prod.mk.injEq,mark]
  grind

theorem evaluate (nd : s.Nodup) (i : y ∈ s) (f : V → Int) :
    acc s (fun z => mark (z = y) * f z) = f y := by
  have h : ∀ z ∈ s, z ≠ y → mark (z = y) * f z = 0 := by
    intro z _ n
    simp [mark,n]
  rw [acc,Xinghan.SignCube.sum_single nd i h]
  simp [mark]

noncomputable def mul (s : List V) (D : List (Edge V)) (f : V → Int) (x : V) :=
  acc s (fun y => A D x y * f y)

theorem expand (nd : s.Nodup) (a : inside s D) (d : simple D) (f : V → Int) (x : V) :
    mul s D f x = row D (fun _ y => f y) x := by
  induction D with
  | nil =>
    change acc _ _ = 0
    apply SignedSum.zero
    intro y _
    simp [A,link,mark]
  | cons e D ih =>
    obtain ⟨u,w⟩ := e
    obtain ⟨i,j⟩ := a _ _ List.mem_cons_self
    have h := ih (fun i j m => a i j (List.mem_cons_of_mem _ m)) (head d).2.2.2
    simp only [mul,step d,Int.add_mul,Int.mul_assoc,acc] at h ⊢
    rw [sum_add,sum_add,sum_scale,sum_scale,h]
    change mark (x = u) * acc _ _ + mark (x = w) * acc _ _ + _ = _
    rw [evaluate nd j,evaluate nd i]
    simp [row,total_cons,mark,eq_comm]
    split <;> split <;> simp

end Xinghan.Joint.KernelMatrix
