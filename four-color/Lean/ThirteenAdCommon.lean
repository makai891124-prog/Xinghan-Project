import ThirteenAdWall

/-! 每条通向五圈的路都穿过同一自由位，因此所有这样的两面配对被同一位承接。 -/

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


variable {k : K G v x l c} {y : Joined V}

theorem Panel.anchored_walk (P : Panel G v x l f c) (k : K G v x l c)
    (r : (P.frame d).anchoredAD) (m : d ∈ l) :
    ∃ i, Walk (cut G v).edge (fun t => ¬ P.onBit k t) d (x i) := by
  obtain ⟨i,h⟩ := P.anchor_path r m
  refine ⟨i,?_⟩
  suffices ∀ y, Reach (cut G v).edge c d y →
      Walk (cut G v).edge (fun t => ¬ P.onBit k t) d y from this _ h
  intro y path
  induction path with
  | start => exact .start (P.anchor_off r)
  | @step a b w e _ ih =>
    have l : ¬P.onBit k b := by
      intro z
      apply P.anchor_off (j := k) r
      exact (tag_eq (lanePin x l) (w.step e trivial)).trans z
    exact ih.step (e.imp And.left And.left) l

theorem Panel.crosses_wall (P : Panel G v x l f c) (s : P.separatesRim j k)
    (ne : j ≠ k) (on : P.onBit j u) (r : (P.frame d).anchoredAD)
    (ua : (cut G v).edge u a) (ad : (cut G v).edge a d) : P.onBit k a := by
  apply byContradiction
  intro no
  obtain ⟨i,path⟩ := P.anchored_walk k r (P.finite.2 _ _ ad).2
  have off : ¬ P.onBit k u := fun p => ne (Option.some.inj (on.symm.trans p))
  have base : Walk (cut G v).edge (fun t => ¬P.onBit k t) u u := .start off
  have road : Walk (cut G v).edge (fun t => ¬P.onBit k t) u d :=
    (base.step (.inl ua) no).step (.inl ad) path.begins
  obtain ⟨z,m,n⟩ := s u on i _ (road.append path)
  exact n m

theorem Panel.bridge_common (P : Panel G v x l f c) (s : P.separatesRim j k)
    (ne : j ≠ k) (surf : Surface (cut G v).edge x fs) (m : P.bridgePair j fs y) :
    P.onBit k y.src ∧ P.onBit k y.dst := by
  obtain ⟨_,b,a⟩ := edges_of_cyclic surf m.1
  obtain ⟨_,a',b'⟩ := edges_of_cyclic surf m.2.1
  exact ⟨P.crosses_wall s ne m.2.2.2.1 m.2.2.2.2 a a',
    P.crosses_wall s ne m.2.2.2.1 m.2.2.2.2 ((cut G v).symm b) ((cut G v).symm b')⟩

def Panel.wallBC (P : Panel G v x l f c) (j k : K G v x l c) :=
  j ≠ k ∧ P.separatesRim j k ∧ ∀ a, P.onBit k a → (P.frame a).mobileBC

theorem Panel.bridge_wall (P : Panel G v x l f c) (rel : P.adSign j p₀ q₀)
    (fill : TriangleSpan (cut G v).edge) (surf : Surface (cut G v).edge x fs)
    (m : P.bridgePair j fs y) : ∃ k, P.wallBC j k := by
  obtain ⟨k,on⟩ := P.mobile_tag m.2.2.1.1
  have ne : j ≠ k := fun e => P.loose_off rel m.2.2.1.1 (e.symm ▸ on)
  have sep := P.wall fill ne m.2.2.2.1 on m.2.2.2.2
    (edges_of_cyclic surf m.1).2.2 (edges_of_cyclic surf m.2.1).2.1
  refine ⟨k,ne,sep,?_⟩
  intro a t
  have no : ¬(P.frame a).ad := fun r => Frame.mobile_not_ad m.2.2.1.1
    (P.frame_good _) ((P.tag_group on t).mpr r)
  have hit := P.frame_free.mp (show tag _ _ _ _ ≠ none from
    fun l => by unfold Panel.onBit at t; rw [t] at l; contradiction)
  exact hit.resolve_left (fun e => no (.inl e.1))

variable (run : AdRun P Q j p₀ q₀)


include run in
theorem AdRun.wall (fill : TriangleSpan (cut G v).edge)
    (surf : Surface (cut G v).edge x fs) : ∃ k, P.wallBC j k := by
  obtain ⟨y,m⟩ := run.some_bridge surf
  exact P.bridge_wall run.relation fill surf m.1

end Xinghan.Joint
