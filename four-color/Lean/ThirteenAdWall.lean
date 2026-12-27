import ThirteenAdPotential

/-! 固定的 AD 邻点确实接到边界，所有沿同组边的走法保留分量势。 -/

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


variable {φ₀ : V → Int} {k : K G v x l c} {y : Joined V}

theorem Panel.rim_tag_off (P : Panel G v x l f c) (j : K G v x l c) (i : Seat) :
    ¬P.onBit j (x i) := by
  unfold onBit
  rw [tag_pin _ _ (show lanePin x l _ from .inr ⟨i,rfl⟩)]
  simp

theorem Panel.rim_level (P : Panel G v x l f c) (pot : P.potential j k φ₀) (i : Seat) :
    φ₀ (x i) = φ₀ (x p) := by
  have adj (l : Seat) := P.no_level_change pot (P.wheel.edge l)
    (.inl ⟨P.rim_tag_off _ _, P.rim_tag_off _ _⟩)
  have h : φ₀ (x p) = φ₀ (x q) := adj p
  have g : φ₀ (x q) = φ₀ (x r) := adj q
  have m : φ₀ (x r) = φ₀ (x s) := adj r
  have t' : φ₀ (x s) = φ₀ (x t) := adj s
  cases i <;> omega

theorem Panel.anchor_path (P : Panel G v x l f c) (h : (P.frame u).anchoredAD) (m : u ∈ l) :
    ∃ i, Reach (cut G v).edge c u (x i) := by
  have pin : tag (cut G v).edge (lanePin x l) c u = none := by
    cases e : tag (cut G v).edge (lanePin x l) c u with
    | none => rfl
    | some k => exact (P.anchor_off (j := k) h e).elim
  have stuck : ¬Free (cut G v).edge (lanePin x l) c u := by
    intro r
    simp [tag,r] at pin
  unfold Free at stuck
  obtain ⟨a,k⟩ := not_forall.mp stuck
  obtain ⟨path,on⟩ := Classical.not_imp.mp k
  have mem : a ∈ l := by
    induction path with
    | start => exact m
    | step _ e _ _ =>
      exact e.elim (fun b => (P.finite.2 _ _ b.1).2) (fun b => (P.finite.2 _ _ b.1).1)
  obtain ⟨i,rfl⟩ := (not_not.mp on).resolve_left (not_not.mpr mem)
  exact ⟨i,path⟩

theorem Panel.mobile_tag (P : Panel G v x l f c) (m : (P.frame a).mobileBC) :
    ∃ k, P.onBit k a := by
  cases e : tag (cut G v).edge (lanePin x l) c a with
  | none => exact (P.frame_free.mpr (Or.inr m) e).elim
  | some k => exact ⟨k,e⟩

theorem Panel.avoid_level (P : Panel G v x l f c) (pot : P.potential j k φ₀)
    {U : V → Prop} (path : Walk (cut G v).edge U a b) (no : ∀ z, U z → ¬ P.onBit k z) :
    φ₀ a = φ₀ b := by
  induction path with
  | start => rfl
  | @step u z h e m ih =>
    have l := P.no_level_change pot (Reduction.undirect e) (.inr ⟨no _ h.ends,no _ m⟩)
    exact ih.trans l

def Panel.separatesRim (P : Panel G v x l f c) (j k : K G v x l c) :=
  ∀ a, P.onBit j a → ∀ i (U : V → Prop), Walk (cut G v).edge U a (x i) →
    ∃ z, P.onBit k z ∧ U z

theorem Panel.wall (P : Panel G v x l f c) (fill : TriangleSpan (cut G v).edge)
    (ne : j ≠ k) (l : P.onBit j u) (m : P.onBit k a)
    (r : (P.frame d).anchoredAD) (ua : (cut G v).edge u a) (ad : (cut G v).edge a d) :
    P.separatesRim j k := by
  obtain ⟨f,h⟩ := P.exact_transfer j k fill
  obtain ⟨e,path⟩ := P.anchor_path r (P.finite.2 _ _ ad).2
  have p := P.level_step h ne ua l m
  have off : ¬P.onBit j a := fun t => ne (Option.some.inj (t.symm.trans m))
  have q := P.no_level_change h ad (.inl ⟨off,P.anchor_off r⟩)
  have ext := (P.same_level h path).trans (P.rim_level h e)
  intro b on i U road
  have z := P.same_level h (P.on_path l on)
  have outside := P.rim_level h i
  apply byContradiction
  intro no
  have eq := P.avoid_level h road (fun z m n => no ⟨z,n,m⟩)
  omega

end Xinghan.Joint
