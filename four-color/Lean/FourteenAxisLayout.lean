import FourteenAxisDevelop

/-! 每张有符号的面看见三个不同方向，空面看见三个相同方向。两种要求都只是边读数之间的相等关系。 -/

namespace Xinghan.Joint.Axis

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
variable {p q : V → Int}

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}
open Xinghan.Joint.RimSignal
variable {r t : Int}
open Xinghan.Joint.Winding
open Xinghan.Joint.TripleField
open Xinghan.Joint.Clusters (part)
variable {A B C : V → V → V → Prop} {θ : V → V → V → Int}
open Xinghan.Joint.Pieces
variable {e f : Edge V}

structure layout (G : Graph V) (fs : List (Face V)) (A : V → V → V → Prop)
    (U : V → V → Int) : Prop where
  ring : ternary U
  edges : aligned G U
  set : Clusters.consistent fs A
  distinct : ∀ x y z, CyclicFace fs x y z → (U x y ≠ U x z ↔ A x y z)

theorem as_layout (a : piece Y fs A σ) (p : ternary U) (t : aligned G U)
    (r : reads fs U σ) : layout G fs A U := by
  refine ⟨p,t,?_,?_⟩
  · intro x y z f
    have i := a.agree x y z f
    constructor
    · intro m
      have e := a.on_set _ _ _ f m
      apply Classical.byContradiction
      intro no
      have h := a.off_set _ _ _ (rotate f) no
      unfold signed at e
      omega
    intro m
    have e := a.on_set _ _ _ (rotate f) m
    apply Classical.byContradiction
    intro no
    have h := a.off_set _ _ _ f no
    unfold signed at e
    omega
  intro x y z f
  have h := r x y z f
  have i := p x y
  have j := p x z
  unfold turn at h
  by_cases e : A x y z
  · have k := a.on_set _ _ _ f e
    unfold signed at k
    exact ⟨fun _ => e,fun _ => by omega⟩
  have k := a.off_set _ _ _ f e
  exact ⟨fun _ => by omega,fun d => False.elim (e d)⟩

def read (U : V → V → Int) (x y z : V) := mid (turn U x y z)

theorem read_spec (U : V → V → Int) (fs : List (Face V)) : reads fs U (read U) := by
  intro x y z _
  rw [read,mid_mod]
  unfold turn
  omega

theorem restore_piece (m : Completion.scene G s v Y fs) (h : layout (cut G v) fs A U) :
    piece Y fs A (read U) := by
  constructor
  · intro x y z f a
    have t := (h.distinct _ _ _ f).mpr a
    have p := h.ring x y
    have q := h.ring x z
    apply mid_nonzero
    unfold turn
    omega
  · intro x y z f a
    have e := h.distinct _ _ _ f
    have d : U x y = U x z := by grind only
    rw [read,turn,d,Int.sub_self]
    rfl
  · intro x y z f
    obtain ⟨p,q,r⟩ := tri_edges m.shortest.1.1 f
    have i := h.distinct _ _ _ f
    have j := h.distinct _ _ _ (rotate f)
    have k := h.distinct _ _ _ (rotate (rotate f))
    rw [← h.set _ _ _ (rotate f)] at k
    rw [h.set _ _ _ f] at i
    rw [← h.edges _ _ p] at j
    rw [← h.edges _ _ q,h.edges _ _ r] at k
    have t := h.ring x y
    have u := h.ring x z
    have w := h.ring y z
    simp only [read,turn,← h.edges _ _ p]
    apply congrArg mid
    by_cases a : A y z x
    · have b := i.mpr a
      have c := j.mpr a
      have d := k.mpr a
      omega
    have b : U x y = U x z := by grind only
    have c : U y z = U x y := by grind only
    omega
  intro x n
  rw [measured (read_spec U fs),inside_sum m.shortest.1 n]
  rfl

end Xinghan.Joint.Axis
