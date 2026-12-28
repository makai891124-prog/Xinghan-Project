import FourteenParityMarksCross

/-! 从一份面标价回推任意点集的奇偶。不需要已有的着色。 -/

namespace Xinghan.Joint.ParityMarks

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
open Xinghan.Joint.StripFlow (sheet)
open Xinghan.Joint.OddFlow (insideList)
open Xinghan.Joint.BinaryRows (row row_at)
open Xinghan.Joint.Relative (one)
open Xinghan.Joint.Repaint (first second)
open Xinghan.Joint.OneSeat (single)
variable {g : V → Color} {μ h : V → Bool} {p : V → Int}
  {α β γ δ : Int} {i₁ i₂ : Seat}
open Xinghan.Joint.SquareStep (small double narrow feeds)
variable {A B : V → V → Prop} {F : (V → V → Prop) → Prop}
  {b₁ b₂ : (V → V → Prop) → Int}
open Xinghan.Joint.UnitCuts
variable {Q : Face V → Int} {f : Face V} {P : V → V → Int}
open Xinghan.Joint.FaceCuts
open Xinghan.Joint.PortField (inlet admissible)
variable {i₃ i₄ o : Seat}
open Xinghan.Joint.PortPairs
open Xinghan.Joint.SquareStep (label centered)
open Xinghan.Joint.Completion (tones)
open Xinghan.Joint.Directed (path)
open Xinghan.Joint.CommonEdge (compatible cutSide)
open Xinghan.Joint.FaceSwitch (inner off fee over possible change)
open Xinghan.Joint.RouteCost (accepts trip atLeast)
variable {p₁ : V → Int}
open Xinghan.Joint.FaceSwitch (avoids)
open Xinghan.Joint.GrowRegion (bypass)
open Xinghan.Joint.FaceSwitch (adjust)
variable {P₁ : V → V → Int}
open Xinghan.Joint.BinaryRows (works)
variable {L : (V → V → Int) → Int} {T : V → V → Int}
open Xinghan.Joint.Forms (probe vanishes constantOn dot)
open Xinghan.Joint.FaceParity (countAt thin mixed)
open Xinghan.Joint.ChangeField (routes)
open Xinghan.Joint.OddFlow (payment)

noncomputable def delta (h : V → Bool) (x y : V) := one (h x) - one (h y)

def gradient (P : V → V → Int) (x y : V) := P x y - P y x

theorem cancel (q : constantOn fs P) (i : ts ⊆ fs) (h : V → Bool) :
    dot (ts.flatMap sides) P (delta h) = 0 := by
  induction ts with
  | nil => rfl
  | cons f ts ih =>
    obtain ⟨x,y,z⟩ := f
    have n : CyclicFace fs x y z := .inl (i List.mem_cons_self)
    have r := ih (fun _ j => i (List.mem_cons_of_mem _ j))
    unfold dot at r ⊢
    rw [List.flatMap_cons,total_append,r]
    simp only [sides,total_cons,delta,q _ _ _ n,q _ _ _ (rotate n)]
    have k (w : V → V → Int) : total [] w = 0 := rfl
    rw [k]
    grind only

theorem closed (d : insideList Y fs D) (r : ∀ i, h (Y i) = false)
    (q : constantOn fs P) : total D (payment (gradient P) h) = 0 := by
  have v := cancel q (List.Subset.refl _) h
  have e : total (border Y) (fun i j => P i j * delta h i j) = 0 := by
    simp [total,border,delta,r]
  unfold dot at v
  rw [Surgery.perm_total d,total_append,total_append,Area.reversed,e,Int.zero_add,← total_add] at v
  rw [← v]
  apply total_on
  intro x y _
  simp only [payment,gradient,delta]
  grind only

def reads (fs : List (Face V)) (D : List (Edge V)) (T P : V → V → Int) :=
  constantOn fs P ∧ ∀ x y, (x,y) ∈ D → (P x y % 2 = P y x % 2 ↔ T x y % 2 = 1)

theorem recovers (d : insideList Y fs D) (t : reads fs D T P) :
    routes fs Y D T := by
  intro h r
  have e := closed d r t.1
  have a := plain (W:=delta h) d r (fun _ _ _ => rfl)
  have k : total D (payment T h) % 2 =
      total D (fun x y => delta h x y - payment (gradient P) h x y) % 2 := by
    apply total_mod
    intro x y i
    have v := t.2 _ _ i
    have w : T x y % 2 = (1 - gradient P x y) % 2 := by unfold gradient; omega
    change (T x y * delta h x y) % 2 =
      (delta h x y - gradient P x y * delta h x y) % 2
    have j : delta h x y - gradient P x y * delta h x y =
        (1 - gradient P x y) * delta h x y := by rw [Int.sub_mul,Int.one_mul]
    rw [j,Int.mul_emod,Int.mul_emod (1 - gradient P x y),w]
  rw [k,total_sub,e,Int.sub_zero,a]

theorem exact (m : sheet G v Y fs) (d : insideList Y fs D) :
    routes fs Y D T ↔ ∃ P, reads fs D T P :=
  ⟨fun t => sign_bit m d t,fun ⟨_,t⟩ => recovers d t⟩

end Xinghan.Joint.ParityMarks
