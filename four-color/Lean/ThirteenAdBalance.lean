import ThirteenAdWord

/-! 这张有向表逐点平衡。给点赋任意整数，端点差之和均为零。 -/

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

theorem Panel.focus_stable (P : Panel G v x l f c) (j : K G v x l c)
    (ab : (cut G v).edge a b) (o : mask c a = mask c b) :
    P.focus j a ↔ P.focus j b := by
  have e : Reach (cut G v).edge c a b := (here _ _ _).step (.inl ⟨ab,o⟩) trivial
  have eq : P.onBit j a ↔ P.onBit j b := by
    unfold onBit
    rw [tag_eq (lanePin x l) e]
  have ad := P.frame_ad (u := a)
  have bd := P.frame_ad (u := b)
  have link := P.frame_link ab
  have s : P.rSide a ↔ (P.frame a).side := Iff.rfl
  have t : P.rSide b ↔ (P.frame b).side := Iff.rfl
  by_cases h : (P.frame a).ad
  · have n := bd.mpr (o ▸ ad.mp h)
    have same := (link.1 h n)
    have side := s.trans ((link.2.2 (.inl h) (.inl n)).trans t.symm)
    simp only [focus,Frame.anchoredAD,eq,side,h,n,same.1,same.2]
    grind only
  have no : ¬(P.frame b).ad := by rw [bd,←o,←ad]; exact h
  have free (l : P.onBit j a) : (P.frame a).b ∧ (P.frame a).c := by
    have t := P.frame_free.mp (show tag _ _ _ _ ≠ none from
      fun z => by unfold onBit at l; rw [l] at z; contradiction)
    exact t.resolve_left (fun k => h (.inl k.1))
  by_cases z : P.onBit j a
  · have u := P.region_same (P.pass_reach (Or.inr (P.frame_free.mpr (.inr (free z)))) e)
    simp [focus,Frame.anchoredAD,h,no,eq,u]
  simp [focus,Frame.anchoredAD,h,no,z,←eq]

noncomputable def Panel.weighFrom (P : Panel G v x l f c) (j k : K G v x l c)
    (φ₀ : V → Int) (a b : V) : Int :=
  (if P.onBit k a ∧ P.focus j b then φ₀ a else 0) -
  (if P.onBit k b ∧ P.focus j a then φ₀ b else 0)

theorem Panel.weighFrom_skew (P : Panel G v x l f c) (j k : K G v x l c)
    (φ₀ : V → Int) (a b : V) :
    P.weighFrom j k φ₀ a b = -P.weighFrom j k φ₀ b a := by
  unfold weighFrom
  omega

theorem Panel.focus_ad (P : Panel G v x l f c) (rel : P.adSign j p₀ q₀)
    (f : P.focus j a) : (P.frame a).ad :=
  f.elim (fun h => (rel a h.1).1) (fun h => h.1.1)

theorem Panel.track_base (P : Panel G v x l f c) (rel : P.adSign j p₀ q₀)
    (wall : P.wallBC j k)
    (φ₀ : V → Int) (ab : (cut G v).edge a b) (o : mask c a = mask c b) (d : V) :
    P.weighFrom j k φ₀ a b + P.weighFrom j k φ₀ b d + P.weighFrom j k φ₀ d a =
      P.flagWeight j k (fun i h => φ₀ h - φ₀ i) (a,b,d) +
      P.flagWeight j k (fun i h => φ₀ h - φ₀ i) (b,d,a) +
      P.flagWeight j k (fun i h => φ₀ h - φ₀ i) (d,a,b) := by
  have e : Reach (cut G v).edge c a b := (here _ _ _).step (.inl ⟨ab,o⟩) trivial
  have eq : P.onBit k a ↔ P.onBit k b := by unfold onBit; rw [tag_eq (lanePin x l) e]
  have never : P.onBit k b → ¬ P.focus j b := fun k h => Frame.mobile_not_ad
    (wall.2.2 b k) (P.frame_good _) (P.focus_ad rel h)
  have same := P.focus_stable j ab o
  simp only [weighFrom,flagWeight,track,eq,same]
  grind only

end Xinghan.Joint
