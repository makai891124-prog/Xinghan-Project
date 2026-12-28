import FourteenParityMarksResult

/-! 指定每一条标记边。零边由首位相等决定，余下两边的箭头由面标价决定。 -/

namespace Xinghan.Joint.Prescribe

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
open Xinghan.Joint.ParityMarks (reads)
variable {ν : V → Bool}

def fits (D : List (Edge V)) (T : V → V → Int) (μ : V → Bool) :=
  ∀ x y, (x,y) ∈ D → T x y % 2 = 1 → μ x = μ y

def polarity (k : Int) : Int := if k % 2 = 0 then 1 else -1

def put (P : V → V → Int) (μ : V → Bool) (x y : V) :=
  if μ x = μ y then (0 : Int) else polarity (P x y)

noncomputable def field (Y : Seat → V) (D : List (Edge V)) (P : V → V → Int)
    (μ : V → Bool) := install Y D (put P μ) (put P μ)

theorem bounded_put (P : V → V → Int) (μ : V → Bool) (x y : V) : small (put P μ x y) := by
  unfold put polarity small
  split
  · omega
  split <;> omega

theorem agree (r : reads fs D T P) (t : fits D T μ) (i : (x,y) ∈ D) :
    put P μ x y = - put P μ y x := by
  by_cases h : μ x = μ y
  · simp [put,h]
  have u : P x y % 2 ≠ P y x % 2 := fun l => h (t x y i ((r.2 _ _ i).mp l))
  simp only [put,ite_eq_right h,ite_eq_right (Ne.symm h),polarity]
  split <;> split <;> omega

theorem agrees (m : sheet G v Y fs) (d : insideList Y fs D)
    (r : reads fs D T P) (t : fits D T μ) (n : CyclicFace fs x y z) :
    field Y D P μ x y = put P μ x y := by
  have h := d.mem_iff.mp (CutPath.mem n)
  rw [List.mem_append,List.mem_append] at h
  rcases h with (k|k)|k
  · exact on_rim m d k
  · exact on_list k
  obtain ⟨⟨a,b⟩,i,k⟩ := List.mem_map.mp k
  cases k
  unfold field
  rw [reverses m d,on_list i,agree r t i,Int.neg_neg]

theorem net (m : sheet G v Y fs) (d : insideList Y fs D)
    (r : reads fs D T P) (t : fits D T μ) (a : thin fs μ) (n : CyclicFace fs x y z) :
    row (field Y D P μ) (x,y,z) = 2 * polarity (P x y) := by
  have v := a _ _ _ n
  rw [row_at,agrees m d r t n,agrees m d r t (rotate n),
    agrees m d r t (rotate (rotate n))]
  unfold put
  rw [r.1 _ _ _ n,r.1 _ _ _ (rotate n)]
  have u := FaceParity.mixed_count v
  rw [row_at] at u
  unfold FaceParity.diff at u
  split <;> split <;> split <;> grind only

theorem legal (m : sheet G v Y fs) (d : insideList Y fs D)
    (r : reads fs D T P) (t : fits D T μ) (a : thin fs μ) :
    narrow (cut G v) fs (field Y D P μ) := by
  refine ⟨fun x y _ => is_small (fun _ _ _ => bounded_put _ _ _ _)
    (fun _ _ _ => bounded_put _ _ _ _) x y,fun x y _ => reverses m d _ _ x y,?_⟩
  intro x y z n
  rw [← row_at,net m d r t a n]
  unfold polarity double
  split <;> omega

end Xinghan.Joint.Prescribe
