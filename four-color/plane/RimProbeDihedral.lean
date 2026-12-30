import RimProbeTen

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {f : V → Hue}
variable {u : Fin 10 → V} {P : Fin 10 → Fin 10 → Prop}


variable {t : Deca}

def circles (a b c d : Fin 10) :=
  (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨
  (c < d ∧ d < a ∧ a < b) ∨ (d < a ∧ a < b ∧ b < c)

lemma circle_rule (z : DiskOrder P) {i j k l : Fin 10} (h : circles i j k l)
    (p : P i k) (q : P j l) : P i j := by
  obtain ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ := h
  · exact z.flat a b c p q
  · exact z.eqv.trans p (z.eqv.symm (z.flat a b c q (z.eqv.symm p)))
  · exact z.eqv.trans p (z.eqv.trans
      (z.flat a b c (z.eqv.symm p) (z.eqv.symm q)) (z.eqv.symm q))
  · exact z.eqv.trans (z.eqv.symm (z.flat a b c (z.eqv.symm q) p)) (z.eqv.symm q)

lemma disk_two (z : diskOrderOn E u) : diskOrderOn E (u ∘ turnTwo) := by
  intro H v
  have a := z H v
  refine ⟨⟨fun _ => a.eqv.refl _,fun d => a.eqv.symm d,fun p q => a.eqv.trans p q⟩,?_⟩
  intro i j k l p q r t s
  have c : circles (turnTwo i) (turnTwo j) (turnTwo k) (turnTwo l) := by
    simp only [circles,turnTwo,Fin.lt_def]
    omega
  exact circle_rule a c t s

lemma disk_mirror (z : diskOrderOn E u) : diskOrderOn E (u ∘ reverseTen) := by
  intro H v
  have a := z H v
  refine ⟨⟨fun _ => a.eqv.refl _,fun d => a.eqv.symm d,fun p q => a.eqv.trans p q⟩,?_⟩
  intro i j k l p q r t s
  have c : circles (reverseTen j) (reverseTen i) (reverseTen l) (reverseTen k) := by
    simp only [circles,reverseTen,Fin.lt_def]
    omega
  exact a.eqv.symm (circle_rule a c s t)

lemma Stalled.turn (h : Stalled t) : Stalled (t ∘ turnTwo) := by
  obtain ⟨V,E,u,T,z,f,v,rfl⟩ := h
  exact ⟨V,E,u ∘ turnTwo,T,⟨disk_two z.disk,z.flex,z.ren,
    fun g m b => z.no g m (fill_turn b)⟩,f,v,rfl⟩

lemma Stalled.reverse (h : Stalled t) : Stalled (t ∘ reverseTen) := by
  obtain ⟨V,E,u,T,z,f,v,rfl⟩ := h
  exact ⟨V,E,u ∘ reverseTen,T,⟨disk_mirror z.disk,z.flex,z.ren,
    fun g m b => z.no g m (fill_reverse b)⟩,f,v,rfl⟩

lemma Stalled.renamed (h : Stalled t) (σ : Hue ≃ Hue) : Stalled (σ ∘ t) := by
  obtain ⟨V,E,u,T,z,f,v,rfl⟩ := h
  exact ⟨V,E,u,T,z,_,z.ren σ f v,rfl⟩

lemma Stalled.obstruction (h : Stalled t) : ¬ FillTen t := by
  obtain ⟨V,E,u,T,z,f,v,rfl⟩ := h
  exact z.no _ v

theorem Stalled.lines (h : Stalled t) :
    ∃ P, Lines t P ∧ ∀ L, whole P L → Stalled (untilAt false L t) := by
  obtain ⟨V,E,u,T,z,f,v,rfl⟩ := h
  obtain ⟨P,k,r⟩ := line_space z.disk z.flex v rfl
  exact ⟨P,k,fun L a => ⟨V,E,u,T,z,r L a⟩⟩

end Frontier

end Xinghan.Plane
