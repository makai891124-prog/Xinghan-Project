import RimProbeFieldBudget

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {m : V → ℕ}

variable [Fintype V] {p : Fin 5 → V} {Q : (V → Hue) → K}
variable {T : Finset Hue} {v u : V} {M : ℕ}


def siteFlat (A : Finset (V → Hue)) (v : V) :=
  ∀ f ∈ A, ∀ g ∈ A, f v = g v

theorem sampleSum.detect (l : Injective z) (Q : (V → Hue) → K) {A : Finset (V → Hue)}
    (t : A.Nonempty) (d : ∀ f ∈ A, Q f ≠ 0) :
    ∃ m, sampleSum A Q z m ≠ 0 ∧ dotBudget (∑ v, m v) ≤ A.card ∧
      (∀ v, m v ≤ 3) ∧ (∀ v, siteFlat A v → m v = 0) := by
  by_cases e : 1 < A.card
  · obtain ⟨v,i,h,w,j,r,o⟩ := siteTones.pick e
    have k (f) (u : f ∈ tonePart A v i) : Q f ≠ 0 := d _ (Finset.mem_filter.mp u).1
    obtain ⟨m,g,a,b,c⟩ := sampleSum.detect l Q (siteTones.present h) k
    have u : m v = 0 := c _ fun _ h₁ _ h₂ =>
      (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
    obtain ⟨s,x,y,f,n⟩ := sampleSum.raise_part l g
    rw [Finset.card_erase_of_mem h] at y n
    refine ⟨s,x,?_,?_,?_⟩
    · have z := (dotBudget.jump (∑ v, m v) (siteTones A v).card (by omega) j).2
      exact ((dotBudget.mono y).trans z).trans ((Nat.mul_le_mul_left _ a).trans r)
    · intro q
      by_cases m : q = v
      · subst q
        omega
      rw [f q m]
      exact b q
    intro q m
    have o : q ≠ v := by
      rintro rfl
      obtain ⟨i,p,j,t,ne⟩ := Finset.one_lt_card.mp w
      obtain ⟨f,y,rfl⟩ := Finset.mem_image.mp p
      obtain ⟨g,b,rfl⟩ := Finset.mem_image.mp t
      exact ne (m f y g b)
    rw [f _ o]
    exact c _ fun _ d _ h => m _ (Finset.mem_filter.mp d).1 _ (Finset.mem_filter.mp h).1
  have k := Finset.card_pos.mpr t
  obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
  exact ⟨fun _ => 0,by simpa [sampleSum,spotReading] using d v (Finset.mem_singleton_self v),
    by simp [dotBudget],fun _ => Nat.zero_le _,fun _ _ => rfl⟩
termination_by A.card
end Frontier

end Xinghan.Plane
