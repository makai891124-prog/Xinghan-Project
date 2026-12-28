import FourteenKernelThreadsTurns

/-! 所有边端读数作同一次比较。任何非零差异的出现次数必为偶数，不要求各读数彼此独立。 -/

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


def weave (h : fields fs D φ ψ) : Weave (I → Bool) V fs D where
  base x i := φ i x
  first x y := corner φ ψ x y x
  last x y := corner φ ψ x y y
  corner x y z e := by
    funext i
    simp only [KernelThreads.corner,(h i).1 x y z e]
  outside x y e := by
    constructor <;> funext i <;> simp [KernelThreads.corner,(h i).2.1 x y e,Gauge.parity]
  cross _ _ e := crossing h e
  stay _ _ e := ⟨continuing h e _,continuing h e _⟩

def gap (a b : I → Bool) (i : I) := a i ^^ b i

def pattern (φ : I → V → Bool) (x y : V) (i : I) := φ i x ^^ φ i y

theorem compare (h : fields fs D φ ψ) (x y : V) :
    gap ((weave h).first x y) ((weave h).last x y) = pattern φ x y := by
  funext i
  change ((φ i x ^^ Gauge.parity (ψ i x y)) ^^ (φ i y ^^ Gauge.parity (ψ i x y))) = _
  simp [Bool.xor_left_comm,Bool.xor_comm,pattern]

theorem even (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (c : closed D) (r : ∀ i, kernel D (φ i))
    (g : (I → Bool) → Int) (off : g (fun _ => false) = 0) :
    total D (fun x y => g (pattern φ x y)) % 2 = 0 := by
  obtain ⟨ψ,h⟩ := simultaneous w j d u c r
  have f : PairedEdges.unordered (fun a b => g (gap a b)) := by
    constructor
    · intro b
      have l : gap b b = fun _ => false := by funext i; simp [gap]
      exact (congrArg g l).trans off
    intro a b
    have l : gap a b = gap b a := by funext i; exact Bool.xor_comm _ _
    exact congrArg g l
  have k := PairedEdges.even w j d u (weave h) f
  unfold PairedEdges.value at k
  simpa only [compare h] using k

theorem occurrence (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (c : closed D) (r : ∀ i, kernel D (φ i))
    (b : I → Bool) (n : b ≠ fun _ => false) :
    total D (fun x y => mark (pattern φ x y = b)) % 2 = 0 :=
  even w j d u c r (fun a => mark (a = b)) (by simp [mark,Ne.symm n])

end Xinghan.Joint.KernelThreads
