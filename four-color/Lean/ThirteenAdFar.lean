import ThirteenAdFreeze

/-! 删去整个 k 后，按还能否到达五边界来选择一套统一的侧向标记。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {θ : Bool}


variable {k : K G v x l c} {y : Joined V} {ts : List (Joined V)}

variable {m : K G v x l c'} {β γ : Bool}


def Panel.nearRim (P : Panel G v x l f c) (k : K G v x l c) (a : V) :=
  ∃ i, Walk (cut G v).edge (fun t => ¬P.onBit k t) a (x i)

noncomputable def Panel.far (P : Panel G v x l f c) (k : K G v x l c) (a : V) : Bool :=
  decide (¬P.nearRim k a)

theorem Panel.far_rim (P : Panel G v x l f c) (k : K G v x l c) (i : Seat) :
    P.far k (x i) = false := by
  have h : P.nearRim k (x i) := ⟨i,.start (P.rim_tag_off k i)⟩
  simp [far,h]

theorem Panel.far_iff (P : Panel G v x l f c) (e : (cut G v).edge a b)
    (ha : ¬P.onBit k a) (hb : ¬P.onBit k b) : P.nearRim k a ↔ P.nearRim k b := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,Walk.append (.step (.start hb) (.inr e) ha) h⟩
  rintro ⟨i,h⟩
  exact ⟨i,Walk.append (.step (.start ha) (.inl e) hb) h⟩

theorem Panel.far_equal (P : Panel G v x l f c) (e : (cut G v).edge a b)
    (ha : ¬P.onBit k a) (hb : ¬P.onBit k b) : P.far k a = P.far k b := by
  simp only [far,P.far_iff e ha hb]

theorem Panel.far_read (P : Panel G v x l f c) (wall : P.wallBC j k)
    (h : a ∈ l) : P.readable j (P.far k a) a := by
  by_cases m : P.nearRim k a
  · have y : P.far k a = false := by simp [far,m]
    rw [y]
    intro g
    obtain ⟨i,n⟩ := m
    obtain ⟨z,p,t⟩ := wall.2.1 _ g i _ n
    exact t p
  have y : P.far k a = true := by simp [far,m]
  rw [y]
  right
  by_cases u : (P.frame a).bc
  · exact .inl u
  exact .inr (by
    apply byContradiction
    intro s
    exact m (P.anchored_walk k ⟨(P.frame_good a).mpr u,s⟩ h))

theorem Frame.relabel_flexible {u w : Frame} {θ φ : Bool} (h : u.link w)
    (e : u.roam → w.roam → θ = φ) : (u.relabel θ).link (w.relabel φ) := by
  refine ⟨h.1,h.2.1,fun a b => ?_⟩
  rw [e a b]
  exact (Frame.relabel_link h φ).2.2 a b

end Xinghan.Joint
