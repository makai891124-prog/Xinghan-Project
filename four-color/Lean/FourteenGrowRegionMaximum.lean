import FourteenGrowRegionGrow

/-! 以尚未收入最小区域的真实有向边位数为非负整数。每次把分界边改成零，余量严格下降。 -/

namespace Xinghan.Joint.GrowRegion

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
open Xinghan.Joint.FaceSwitch (bounded_at cost frame edge_out off_zero hit_one adjust)
open Xinghan.Joint.PortReach (reached)

noncomputable def left (fs : List (Face V)) (A : V → V → Prop) :=
  total (fs.flatMap sides) (hit (other A))

theorem nonneg (D : List (Edge V)) (A : V → V → Prop) : 0 ≤ total D (hit A) := by
  induction D with
  | nil => exact Int.le_refl _
  | cons f D ih =>
    obtain ⟨x,y⟩ := f
    have e : 0 ≤ hit A x y := by unfold hit; split <;> omega
    rw [total_cons]
    omega

theorem order (e : ∀ i j, (i,j) ∈ D → A i j → B i j) :
    total D (hit (other B)) ≤ total D (hit (other A)) := by
  induction D with
  | nil => exact Int.le_refl _
  | cons f D ih =>
    obtain ⟨x,y⟩ := f
    have a := ih (fun _ _ t => e _ _ (List.mem_cons_of_mem _ t))
    have b := e x y List.mem_cons_self
    have u : hit (other B) x y ≤ hit (other A) x y := by unfold hit other; grind only
    rw [total_cons,total_cons]
    omega

theorem decrease (a : strict fs A B) : left fs B < left fs A := by
  obtain ⟨t,x,y,e,l,r⟩ := a
  have k := List.perm_cons_erase e
  let D := (fs.flatMap sides).erase (x,y)
  have s := order (D := D) (A := A) (B := B)
    (fun _ _ u => t _ _ (k.mem_iff.mpr (List.mem_cons_of_mem _ u)))
  have p : hit (other A) x y = 1 := by simp [hit,other,l]
  have q : hit (other B) x y = 0 := by simp [hit,other,r]
  unfold left
  rw [Surgery.perm_total k,Surgery.perm_total k (hit (other A)),total_cons,total_cons,p,q]
  unfold D at s
  omega

def maximal (G : Graph V) (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V))
    (W : V → V → Int) :=
  standard G Y fs W ∧ ∀ U, standard G Y fs U →
    left fs (reached Y fs D W) ≤ left fs (reached Y fs D U)

theorem exists_max (a : standard G Y fs W) (D : List (Edge V)) :
    ∃ U, maximal G Y fs D U := by
  let good (k : Int) := ∃ U, standard G Y fs U ∧ left fs (reached Y fs D U) = k
  have k : good (left fs (reached Y fs D W)) := ⟨_,a,rfl⟩
  have t : ∀ n, good n → 0 ≤ n := by
    rintro _ ⟨U,_,rfl⟩
    exact nonneg _ _
  obtain ⟨n,⟨U,b,rfl⟩,m⟩ := RouteCost.least good t k
  exact ⟨U,b,fun z h => m _ ⟨z,h,rfl⟩⟩

theorem all_short (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : maximal (cut G v) Y fs D W) (h : core fs D (row W) A)
    (s : cutSide D A x y) : bypass (cut G v) Y W x y := by
  apply Classical.byContradiction
  intro n
  obtain ⟨U,b,_,_,r⟩ := advance m d a.1 h s n
  have u := PortReach.least m d a.1
  have v : contains fs (reached Y fs D W) A := fun _ _ i j => u.2 _ _ i j _ h.1
  have e := order v
  have k := a.2 U b
  have l := decrease r
  unfold left at k l
  omega

end Xinghan.Joint.GrowRegion
