import RimProbeWeaveSend

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}

variable {d₁ d₂ : S → Hue} {W : S → Prop} {F H B : Finset S}

variable {T : Prop} {P : S ⊕ S → Prop} {p₀ p₁ : S ⊕ S}

variable {J : S → Prop} {C : Finset S}

lemma winSites.debit (z t : S → Hue) (σ : Hue → Hue) (U W : S → Prop) :
    let B := winSites z t σ U W
    let C := paySites z t σ
    let P := Sum.elim U W
    reachedAt (B ∪ C) (receive C U) P \ readyAt (B ∪ C) (launch C U) P ⊆
      C.filter (splitRead U W) := by
  intro B C P i d
  obtain ⟨q,e⟩ := Finset.mem_sdiff.mp d
  obtain ⟨k,r,b,c⟩ := reachedAt.mem.mp q
  have a : i ∈ C := by
    rcases Finset.mem_union.mp k with h|h
    · exact False.elim ((Finset.mem_sdiff.mp (routed z t σ U W h)).2 q)
    exact h
  refine Finset.mem_filter.mpr ⟨a,?_⟩
  intro v
  apply e
  refine readyAt.mem.mpr ⟨k,?_⟩
  intro s f
  rcases b with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rcases f with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact v.mpr c
  · exact c
  · exact c
  exact v.mp c

lemma exchange_by_card {A : Type} [DecidableEq A] {K L : Finset A}
    (h : K.card ≤ L.card) : (K \ L).card ≤ (L \ K).card := by
  have a := Finset.card_sdiff_add_card_inter K L
  have b := Finset.card_sdiff_add_card_inter L K
  rw [Finset.inter_comm] at b
  omega
end Frontier

end Xinghan.Plane
