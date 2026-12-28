import FourteenPairedEdgesResult

/-! 一次装入任意一族核向量。每一处角标记下这整族读数，对每一条实边使用同一个换向约定。 -/

namespace Xinghan.Joint.KernelThreads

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

variable {φ : I → V → Bool} {ψ : I → V → V → Int}


def fields (fs : List (Face V)) (D : List (Edge V))
    (φ : I → V → Bool) (ψ : I → V → V → Int) :=
  ∀ i, constantOn fs (ψ i) ∧ (∀ x y, (x,y) ∉ fs.flatMap sides → ψ i x y = 0) ∧
    ∀ x y, (ψ i x y - ψ i y x) % 2 = A D x y * DiskDual.diff (φ i) x y % 2

theorem simultaneous (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (c : closed D) (r : ∀ i, kernel D (φ i)) :
    ∃ ψ, fields fs D φ ψ := by
  have m := StripFlow.underlying w
  have b : ∀ x y, (x,y) ∈ D → (cut G v).edge x y :=
    fun x y k => (j x y).mp (.inl (u.subset k))
  have h : inside s D := fun x y k => w.supp.2 x y (b x y k).1
  have f := fun i => DiskDual.potential m h w.supp.1 (AdjacencySum.sub d u) b c (r i)
  exact ⟨fun i => Classical.choose (f i),fun i => Classical.choose_spec (f i)⟩

def corner (φ : I → V → Bool) (ψ : I → V → V → Int) (x y z : V) (i : I) :=
  φ i z ^^ Gauge.parity (ψ i x y)

theorem turn {a b : Bool} {m n : Int}
    (k : (m-n)%2 = (one a - one b)%2) :
    (a ^^ Gauge.parity m) = (b ^^ Gauge.parity n) := by
  apply Bool.eq_iff_iff.mpr
  cases a <;> cases b <;> simp [Gauge.parity,one] at k ⊢ <;> omega

theorem reverse_turn {a b : Bool} {m n : Int}
    (k : (m-n)%2 = (one a - one b)%2) :
    (b ^^ Gauge.parity m) = (a ^^ Gauge.parity n) := turn (by omega)

theorem crossing (h : fields fs D φ ψ) (t : link D x y) :
    corner φ ψ x y x = corner φ ψ y x y ∧ corner φ ψ x y y = corner φ ψ y x x := by
  have v (i : I) := (h i).2.2 x y
  simp only [A,mark,t,ite_true,Int.one_mul,DiskDual.diff] at v
  exact ⟨funext fun i => turn (v i),funext fun i => reverse_turn (v i)⟩

theorem continuing (h : fields fs D φ ψ) (t : ¬ link D x y) (z : V) :
    corner φ ψ x y z = corner φ ψ y x z := by
  funext i
  have v := (h i).2.2 x y
  simp only [A,mark,t,ite_false,Int.zero_mul] at v
  exact turn (by omega)

end Xinghan.Joint.KernelThreads
