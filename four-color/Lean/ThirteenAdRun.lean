import ThirteenFanResult

/-! 在 AD 控制位的一个分支中逐行读取真实出发者与真实返回者。 -/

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


def Panel.adSign (P : Panel G v x l f c) (j : K G v x l c) (p₀ q₀ : Bool) :=
  ∀ a, P.onBit j a → (P.frame a).ad ∧ (p₀ = q₀ ↔ P.rSide a)

structure AdRun (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j : K G v x l c) (p₀ q₀ : Bool) where
  bad : ¬ DoubleUse G v
  relation : P.adSign j p₀ q₀
  ι : Bits G v x l c' → Bits G v x l c
  κ : Bits G v x l c' → Bits G v x l c
  go : P.bothSteps Q ι κ id
  h : P.rowSet j p₀ ι
  k : P.rowSet j q₀ κ

theorem Panel.ad_sign (P : Panel G v x l f c) (tagged : P.onBit j a)
    (ad : (P.frame a).ad) (eq : p₀ = q₀ ↔ P.rSide a) : P.adSign j p₀ q₀ := by
  intro b on
  have way := P.pass_reach (.inl (P.frame_ad.mp ad)) (P.on_path tagged on)
  exact ⟨(P.tag_group tagged on).mp ad,eq.trans (P.region_same way)⟩

theorem Panel.ad_legs (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (bad : ¬ DoubleUse G v)
    (same : Same (lanePin x l) c c') (other : Same (lanePin x l) c c'')
    (pass : P.throughAll Q) (again : P.throughAll R)
    (rel : P.adSign j p₀ q₀)
    (spec : ∀ σ, (P.leads Q σ ↔ σ j = p₀) ∧ (P.leads R σ ↔ σ j ≠ p₀) ∧
      (P.comes Q σ ↔ σ j = q₀) ∧ (P.comes R σ ↔ σ j ≠ q₀)) :
    Nonempty (AdRun P Q j p₀ q₀) ∧ Nonempty (AdRun P R j (!p₀) (!q₀)) := by
  obtain ⟨ι,κ,go,_,_,m,n⟩ := P.through_code Q bad same pass
  obtain ⟨ι',κ',go',_,_,m',n'⟩ := P.through_code R bad other again
  have two {b d : Bool} : d ≠ b ↔ d = !b := by cases b <;> cases d <;> decide
  have rel' : P.adSign j (!p₀) (!q₀) := by
    intro y on
    obtain ⟨ad,eq⟩ := rel y on
    exact ⟨ad,by rw [←eq]; cases p₀ <;> cases q₀ <;> decide⟩
  exact ⟨⟨⟨bad,rel,ι,κ,go,fun σ => (spec σ).1.symm.trans (m σ),
    fun σ => (spec σ).2.2.1.symm.trans (n σ)⟩⟩,
    ⟨⟨bad,rel',ι',κ',go',fun σ => ((spec σ).2.1.trans two).symm.trans (m' σ),
     fun σ => ((spec σ).2.2.2.trans two).symm.trans (n' σ)⟩⟩⟩

theorem Panel.on_ad_adjacent (P : Panel G v x l f c) (rel : P.adSign j p₀ q₀)
    (on : P.onBit j u) (e : (cut G v).edge u a) :
    P.onBit j a ∨ (P.frame a).bc := by
  by_cases t : (P.frame a).bc
  · exact .inr t
  have ad := P.frame_ad.mp (rel u on).1
  have ad' := P.frame_ad.mp ((P.frame_good a).mpr t)
  have eq : mask c u = mask c a := by
    cases l : mask c u <;> cases m : mask c a <;> cases n : (f B).1 <;> grind only
  have way : Reach (cut G v).edge c u a := (here _ _ _).step (.inl ⟨e,eq⟩) trivial
  exact .inl ((tag_eq (lanePin x l) way).symm.trans on)

end Xinghan.Joint
