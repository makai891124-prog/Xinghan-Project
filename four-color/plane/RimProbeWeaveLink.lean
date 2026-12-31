import RimProbeWeaveWalk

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

theorem bids.wins (b : bids z t σ B J) (P : S ⊕ S → Prop) :
    let C := paySites z t σ
    readyAt (B ∪ C) (launch C J) P \ reachedAt (B ∪ C) (receive C J) P ⊆
      winSites z t σ (fun i => P (.inl i)) (fun i => P (.inr i)) := by
  intro C i h
  obtain ⟨d,e⟩ := Finset.mem_sdiff.mp h
  obtain ⟨r,k⟩ := readyAt.mem.mp d
  have n : ∀ a, receive C J i a → ¬ P a :=
    fun a q f => e (reachedAt.mem.mpr ⟨r,a,q,f⟩)
  have q : i ∈ B := by
    rcases Finset.mem_union.mp r with a|a
    · exact a
    exact False.elim (n (.inl i) (.inr ⟨rfl,.inl a⟩) (k _ (.inl ⟨rfl,.inl a⟩)))
  obtain ⟨a,u,v⟩ := b i q
  refine winSites.mem.mpr ⟨a,?_⟩
  by_cases g : J i
  · exact .inl ⟨k _ (.inl ⟨rfl,.inr g⟩),n _ (.inl ⟨rfl,.inr g⟩),u g⟩
  exact .inr ⟨k _ (.inr ⟨rfl,.inr g⟩),n _ (.inr ⟨rfl,.inr g⟩),v g⟩

theorem splitRead.pays (C B : Finset S) (J : S → Prop) (P : S ⊕ S → Prop) :
    C.filter (splitRead (fun i => P (.inl i)) (fun i => P (.inr i))) ⊆
      reachedAt (B ∪ C) (receive C J) P \ readyAt (B ∪ C) (launch C J) P := by
  intro i h
  obtain ⟨k,n⟩ := Finset.mem_filter.mp h
  apply Finset.mem_sdiff.mpr
  refine ⟨reachedAt.mem.mpr ⟨Finset.mem_union_right _ k,?_⟩,?_⟩
  · by_cases r : P (.inl i)
    · exact ⟨_,.inr ⟨rfl,.inl k⟩,r⟩
    by_cases s : P (.inr i)
    · exact ⟨_,.inl ⟨rfl,.inl k⟩,s⟩
    exact False.elim (n (iff_of_false r s))
  intro v
  have w := (readyAt.mem.mp v).2
  exact n (iff_of_true (w _ (.inl ⟨rfl,.inl k⟩)) (w _ (.inr ⟨rfl,.inl k⟩)))
end Frontier

end Xinghan.Plane
