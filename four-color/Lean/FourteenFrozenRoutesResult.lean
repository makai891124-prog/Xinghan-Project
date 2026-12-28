import FourteenFrozenRoutesTrace

/-! 两条共用的有向迹上每一步的颜色都与原图一致。这个全称量词只要求五圈与每张面的整数净和固定。 -/

namespace Xinghan.Joint.FrozenRoutes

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
open Xinghan.Joint.CommonEdge (compatible fromPanel)
open Xinghan.Joint.SquareStep (read same_read)
variable {q H₁ H₂ : V → Int} {R : V → V → Prop}
open Xinghan.Joint.Heights
open Xinghan.Joint.TwoTrails (trail pairing common secondStart firstEnd)

noncomputable def code (g : V → Color) := label ∘ Prod.swap ∘ g

def sameRecord (Y : Seat → V) (fs : List (Face V)) (g g' : V → Color) :=
  (∀ i, g' (Y i) = g (Y i)) ∧ ∀ f ∈ fs, row (fromPanel g) f = row (fromPanel g') f

def immutable (G : Graph V) (Y : Seat → V) (fs : List (Face V))
    (g : V → Color) (E : List (Edge V)) :=
  ∀ x y, (x,y) ∈ E → ∀ g', Proper G.edge g' → sameRecord Y fs g g' →
    g' x = g x ∧ g' y = g y

theorem asFiber {g' : V → Color} (b : Proper G.edge g') (h : sameRecord Y fs g g') :
    fiber G Y fs (code g) (code g') := by
  refine ⟨?_,?_,h.2⟩
  · intro x y e u
    apply b _ _ e
    simp only [Function.comp_apply,code,SquareStep.inverse] at u
    exact congrArg Prod.swap u
  intro i
  simp [code,h.1]

theorem sameAt {g' : V → Color} (b : Proper G.edge g') (h : sameRecord Y fs g g')
    (t : fixed G Y fs (code g) x) : g' x = g x := by
  have k := t _ (asFiber b h)
  have v : read (code g' x) = read (code g x) := same_read.mpr (by omega)
  simp only [code,Function.comp_apply,SquareStep.inverse] at v
  exact congrArg Prod.swap v

theorem invariant (m : sheet G v Y fs)
    (c : compatible (cut G v) Y fs (row (fromPanel g)) (fromPanel g))
    (r : trail (Y i₁) E (Y i₂))
    (h : follows (arrow (cut G v) (fromPanel g)) E) :
    immutable (cut G v) Y fs g E := by
  intro x y e g' b u
  have t := freeze (p := code g) m c.1 r h e
  exact ⟨sameAt b u t.1,sameAt b u t.2⟩

theorem shared (m : sheet G v Y fs) (d : insideList Y fs D)
    (t : Panel G v Y l tones g) (bad : ¬Colorable G.edge) :
    ∃ A E T, core fs D (row (fromPanel g)) A ∧
      pairing (Y .s) (secondStart Y A) (firstEnd Y A) (Y .t) E T ∧
      (E ++ T).Nodup ∧ (∀ x y, (x,y) ∈ E ++ T → A x y ∧ ¬A y x) ∧
      immutable (cut G v) Y fs g (E ++ T) := by
  obtain ⟨A,a,E,T,h,n,k,w⟩ := TwoTrails.all_panels m d t bad
  refine ⟨A,E,T,a,h,n,w,?_⟩
  have c := CommonEdge.apply_panel m t
  have u : follows (arrow (cut G v) (fromPanel g)) (E ++ T) :=
    fun x y e => ⟨(k x y e).1,(k x y e).2 _ c⟩
  have e : follows (arrow (cut G v) (fromPanel g)) E := fun _ _ i => u _ _ (List.mem_append_left _ i)
  have f : follows (arrow (cut G v) (fromPanel g)) T := fun _ _ i => u _ _ (List.mem_append_right _ i)
  obtain ⟨⟨i,ix⟩,⟨j,jx⟩⟩ := rim_end Y A
  rw [ix,jx] at h
  intro x y v
  rcases h with ⟨l,r⟩|⟨l,r⟩ <;>
    exact (List.mem_append.mp v).elim (invariant m c l e _ _) (invariant m c r f _ _)

end Xinghan.Joint.FrozenRoutes
