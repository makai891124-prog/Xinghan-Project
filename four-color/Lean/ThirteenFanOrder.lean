import ThirteenFanShape

/-! 按同一方向排列各端带初色的邻点。 -/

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

variable {i₁ i₂ i₃ i₄ i₅ i₆ : V} {k₁ k₂ k₃ k₄ k₅ k₆ : V}
variable {y m n : V} {δ : Bits G v x l c}


theorem Panel.six_cover (P : Panel G v x l f c)
    (surf : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (seen : Seen fs u) (on : P.onBit j u) (ent : P.six_entries fs u a b d e g h)
    (i : V) (iu : (cut G v).edge i u) (ad : (P.frame i).ad) :
    i ∈ [a,b,d,e,g,h] := by
  obtain ⟨_,r⟩ := edge_seen surf links seen ((cut G v).symm iu) on
  obtain ⟨_,s⟩ := P.across surf on r
  simpa using ent.2.mem_iff.mp (P.in_entry s ad)

variable (run : StarRun P Q R j p₀ q₀)

theorem StarRun.ordered_six (surf : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (len : (P.star j fs).length = 12) (k : run.complete_arm fs u z) :
    ∃ y d a w b e, P.fixedSix u z y d a w b e ∧
      (FanSix fs u z y d a w b e ∨ FanSix fs u z e b w a d y) := by
  obtain ⟨p,q,a,b,d,e,g,h,⟨s₁,s₂,s₃,s₄,s₅,s₆,s₇⟩,ent,_,_⟩ := k
  have get (y : V) (m : (y,u) ∈ [(a,u),(b,u),(d,u),(e,u),(g,u),(h,u)]) :
      (P.frame y).ad := (show P.into u (y,u) from
        of_decide_eq_true (List.mem_filter.mp (ent.2.mem_iff.mpr m)).2).2
  have a₁ := get a (by simp)
  have a₂ := get b (by simp)
  have a₃ := get d (by simp)
  have a₄ := get e (by simp)
  have a₅ := get g (by simp)
  have a₆ := get h (by simp)
  obtain ⟨f₁,r₁,_⟩ := run.slope_step surf len p s₂ a₁ a₂
  obtain ⟨f₂,r₂,_⟩ := run.slope_step surf len p s₃ a₂ a₃
  obtain ⟨f₃,r₃,_⟩ := run.slope_step surf len p s₄ a₃ a₄
  obtain ⟨f₄,r₄,_⟩ := run.slope_step surf len p s₅ a₄ a₅
  obtain ⟨f₅,r₅,_⟩ := run.slope_step surf len p s₆ a₅ a₆
  have fixed := ViewPair.aligned_outer
    (ViewPair.aligned_rot (run.aligned surf len s₂ (.inl p.1.1))) (run.outer_now a₁)
  obtain ⟨_,za,au⟩ := edges_of_cyclic surf s₁
  obtain ⟨_,ab,bu⟩ := edges_of_cyclic surf s₂
  obtain ⟨_,bd,du⟩ := edges_of_cyclic surf s₃
  obtain ⟨_,de,eu⟩ := edges_of_cyclic surf s₄
  obtain ⟨_,eg,gu⟩ := edges_of_cyclic surf s₅
  obtain ⟨_,gh,hu⟩ := edges_of_cyclic surf s₆
  have hz := (edges_of_cyclic surf s₇).2.1
  have rim : OuterSix (cut G v).edge z a b d e g h := ⟨ent.1,za,ab,bd,de,eg,gh,hz⟩
  have cover := P.six_cover surf links p.2.1 p.1.1 ent
  rcases fixed with aa|dd
  · have hb := f₁.mp aa
    have hd := r₂.mp hb
    have he := f₃.mp hd
    have hg := r₄.mp he
    have hh := f₅.mp hg
    exact ⟨a,b,d,e,g,h,⟨rim,⟨au,run.force_a aa a₁⟩,⟨bu,run.force_d hb a₂⟩,
      ⟨du,run.force_a hd a₃⟩,⟨eu,run.force_d he a₄⟩,⟨gu,run.force_a hg a₅⟩,
      ⟨hu,run.force_d hh a₆⟩,cover⟩,.inl ⟨s₁,s₂,s₃,s₄,s₅,s₆,s₇⟩⟩
  have hb := r₁.mp dd
  have hd := f₂.mp hb
  have he := r₃.mp hd
  have hg := f₄.mp he
  have hh := r₅.mp hg
  exact ⟨h,g,e,d,b,a,⟨rim.rev (fun e => (cut G v).symm e),
    ⟨hu,run.force_a hh a₆⟩,⟨gu,run.force_d hg a₅⟩,
    ⟨eu,run.force_a he a₄⟩,⟨du,run.force_d hd a₃⟩,⟨bu,run.force_a hb a₂⟩,
    ⟨au,run.force_d dd a₁⟩,fun i l ad =>
      (List.mem_reverse).mpr (cover i l ad)⟩,.inr ⟨s₁,s₂,s₃,s₄,s₅,s₆,s₇⟩⟩

end Xinghan.Joint
