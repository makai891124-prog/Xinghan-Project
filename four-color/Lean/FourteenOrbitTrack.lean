import FourteenSingleFrameResult

/-! 固定第一位和标记。相邻两面之间，第三点的第二位是否翻转有共同的判据。 -/

namespace Xinghan.Joint.Orbit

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
open Xinghan.Joint.Prescribe (fits realized)
variable {g₁ g₂ : V → Color} {b₀ b₁' t₁ t₂ : Bool}
open Xinghan.Joint.Crease (side)

def records (fs : List (Face V)) (D : List (Edge V)) (T : V → V → Int) (g : V → Color) :=
  ∀ x y, (x,y) ∈ D → (OddFlow.current fs g x y ≠ 0 ↔ T x y % 2 = 1)

def tracks (fs : List (Face V)) (g g₁ : V → Color) :=
  ∀ x y z w, CyclicFace fs x y z → CyclicFace fs y x w →
    first g x = first g y → (g z = g w ↔ g₁ z = g₁ w)

theorem both_mem (m : sheet G v Y fs) (d : insideList Y fs D)
    (n : CyclicFace fs x y z) (f : CyclicFace fs y x w) :
    (x,y) ∈ D ∨ (y,x) ∈ D := by
  have h := d.mem_iff.mp (CutPath.mem n)
  rw [List.mem_append,List.mem_append] at h
  rcases h with (i|i)|i
  · have j := d.mem_iff.mp (CutPath.mem f)
    have k := Surgery.rim_clean m.wheel _ _ i
    rw [List.mem_append,List.mem_append] at j
    rcases j with (l|l)|l
    · exact False.elim (k l)
    · exact Or.inr l
    obtain ⟨⟨_,_⟩,t,u⟩ := List.mem_map.mp l
    cases u
    exact Or.inl t
  · exact Or.inl i
  obtain ⟨⟨_,_⟩,t,u⟩ := List.mem_map.mp i
  cases u
  exact Or.inr t

theorem transfer (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : Proper (cut G v).edge g) (b : Proper (cut G v).edge g₁)
    (c : first g = first g₁) (r : records fs D T g) (t : records fs D T g₁) :
    tracks fs g g₁ := by
  have q {x y z w : V} (n : CyclicFace fs x y z) (f : CyclicFace fs y x w)
      (e : first g x = first g y) (i : (x,y) ∈ D) : g z = g w ↔ g₁ z = g₁ w := by
    have h := (r _ _ i).trans (t _ _ i).symm
    rw [OddFlow.live m a n f,OddFlow.live m b n f,← c,and_iff_right e,and_iff_right e] at h
    grind only
  intro x y z w n f e
  rcases both_mem m d n f with i|i
  · exact q n f e i
  exact eq_comm.trans ((q f n e.symm i).trans eq_comm)

theorem twin (m : sheet G v Y fs) (c : tracks fs g g₁)
    (n : side fs x y z) (f : side fs x y w) (e : first g x = first g y) :
    g z = g w ↔ g₁ z = g₁ w := by
  rcases n with n|n <;> rcases f with f|f
  · have h := Core.one_third m.wheel m.shortest (rotate (rotate n)) (rotate (rotate f))
    simp [h]
  · exact c _ _ _ _ n f e
  · exact c _ _ _ _ n f e.symm
  have h := Core.one_third m.wheel m.shortest (rotate (rotate n)) (rotate (rotate f))
  simp [h]

end Xinghan.Joint.Orbit
