import FourteenPortFieldRim

/-! 一般四色等价于在删点圆盘上给各面定正二或负二，使总和为二，并满足带有两个相邻输入的区域不等式。 -/

namespace Xinghan.Joint.PortField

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
open Xinghan.Joint.SquareStep (port)

def admissible (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V)) (i : Seat)
    (Q : Face V → Int) :=
  (∀ f ∈ fs, double (Q f)) ∧ mass fs Q allSides = 2 ∧
    ∀ A, region fs A → -capacity D A ≤ request Y fs (inlet Y i) Q A ∧
      request Y fs (inlet Y i) Q A ≤ capacity D A

theorem criterion (m : Fixed.Wheel G v Y) :
    admissible Y fs D i₁ Q ↔ (∀ f ∈ fs, double (Q f)) ∧ attainable Y fs D (inlet Y i₁) Q := by
  unfold admissible
  have t : request Y fs (inlet Y i₁) Q allSides = 0 ↔ mass fs Q allSides = 2 := by
    unfold request
    rw [two m]
    omega
  constructor
  · rintro ⟨k,l,u⟩
    exact ⟨k,t.mpr l,fun _ b => (u _ b).2⟩
  rintro ⟨k,u⟩
  exact ⟨k,t.mp u.1,fun _ b => absolute u b⟩

theorem precise (m : sheet G v Y fs) (d : insideList Y fs D) :
    admissible Y fs D i₁ Q ↔ ∃ W, narrow (cut G v) fs W ∧ feeds Y i₁ W ∧
      ∀ f ∈ fs, row W f = Q f := by
  rw [criterion m.wheel]
  constructor
  · rintro ⟨k,u⟩
    obtain ⟨W,a,h,t⟩ := FaceCuts.lift m d (fun _ _ _ => unit _ _ _ _) k u
    exact ⟨_,a,trigger m.wheel h,t⟩
  rintro ⟨W,a,h,t⟩
  obtain ⟨k,u⟩ := lower m d a (cover m.wheel h)
  have e : request Y fs (inlet Y i₁) (row W) = request Y fs (inlet Y i₁) Q := by
    funext A
    unfold request mass
    rw [List.map_congr_left (l := fs) (f := fun f => hit A f.1 f.2.1 * row W f)
      (g := fun f => hit A f.1 f.2.1 * Q f) (fun f i => by rw [t f i])]
  unfold attainable at *
  rw [e] at u
  exact ⟨fun f i => by rw [← t f i]; exact k f i,u⟩

theorem equivalence (m : sheet G v Y fs) (d : insideList Y fs D) :
    Colorable G.edge ↔ ∃ i Q, admissible Y fs D i Q := by
  rw [SquareStep.equivalence m]
  constructor
  · rintro ⟨i,W,a,p⟩
    exact ⟨i,row W,(precise m d).mpr ⟨_,a,p,fun _ _ => rfl⟩⟩
  rintro ⟨i,Q,e⟩
  obtain ⟨W,a,p,_⟩ := (precise m d).mp e
  exact ⟨i,W,a,p⟩

def target := ∀ (V : Type) (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
  (fs : List (Face V)), Completion.scene G s v Y fs →
    ∀ D, insideList Y fs D → ∃ i Q, admissible Y fs D i Q

theorem four_iff_cuts : FourColor ↔ target := by
  rw [Completion.four_iff_exit]
  constructor
  · intro h V G s v Y fs m D d
    exact (equivalence (StripFlow.underlying m) d).mp
      ((double_iff m.wheel.rim rfl).mp (h V G s v Y fs m))
  intro h V G s v Y fs m
  obtain ⟨_,D,d⟩ := m.shortest.1
  exact (double_iff m.wheel.rim rfl).mpr
    ((equivalence (StripFlow.underlying m) d).mpr (h V G s v Y fs m D d))

end Xinghan.Joint.PortField
