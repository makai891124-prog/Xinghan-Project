import RimProbeGridMeet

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
variable {I J H : Finset Hue} {r s : Hue}

lemma hue_outside_three : ∀ a b c : Hue, ∃ i, i ≠ a ∧ i ≠ b ∧ i ≠ c := by decide

theorem gridMatch.avoid (p : gridMatch z t x σ) (r : Hue) :
    ∃ i, z i ≠ z x ∧ t i ≠ t x ∧ z i ≠ r ∧ t i ≠ r := by
  have e : Bijective σ := (Fintype.bijective_iff_injective_and_card _).mpr ⟨p.inj,rfl⟩
  obtain ⟨j,m⟩ := e.2 r
  obtain ⟨d,a,b,c⟩ := hue_outside_three (z x) r j
  obtain ⟨i,u,v⟩ := p.present d
  refine ⟨i,?_,?_,?_,?_⟩
  · rw [u]; exact a
  · rw [v,←p.mark]; exact fun k => a (p.inj k)
  · rw [u]; exact b
  rw [v,←m]; exact fun k => c (p.inj k)

lemma adjust_away {a b A B : Hue} (q : a ≠ A) (d : A ≠ B)
    (l : a ≠ r) (h : b ≠ r) :
    ∃ τ : Hue → Hue, Injective τ ∧ τ r = r ∧ τ b = a ∧ A ≠ τ B := by
  let e := Equiv.swap b a
  have g : e b = a := Equiv.swap_apply_left _ _
  have f : e r = r := Equiv.swap_apply_of_ne_of_ne h.symm l.symm
  by_cases y : A = e B
  · by_cases u : A = r
    · exact False.elim (by
        have k := e.injective (y.symm.trans (u.trans f.symm))
        exact d (u.trans k.symm))
    obtain ⟨c,j,k,w⟩ := hue_outside_three A r a
    refine ⟨(Equiv.swap A c) ∘ e,(Equiv.swap A c).injective.comp e.injective,?_,?_,?_⟩
    · rw [comp_apply,f,Equiv.swap_apply_of_ne_of_ne (Ne.symm u) k.symm]
    · rw [comp_apply,g,Equiv.swap_apply_of_ne_of_ne q w.symm]
    rw [comp_apply,←y,Equiv.swap_apply_left]
    exact j.symm
  exact ⟨e,e.injective,f,g,y⟩

end Frontier

end Xinghan.Plane
