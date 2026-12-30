import RimProbeDihedral

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {f : V → Hue}
variable {u : Fin 10 → V} {P : Fin 10 → Fin 10 → Prop}


variable {t : Deca}

abbrev Tag := Fin 10 → Bool
variable {X Y Z : Tag} {i j : Fin 10}

def shadeTag (X : Tag) (t : Deca) : Deca :=
  fun i => if X i then invert false (t i) else t i

def intactTag (P : Fin 10 → Fin 10 → Prop) (X : Tag) := whole P (fun i => X i = true)

structure Snag (t : Deca) (P : Fin 10 → Fin 10 → Prop) : Prop extends Lines t P where
  trap : ∀ X, intactTag P X → Stalled (shadeTag X t)

theorem Stalled.snag (h : Stalled t) : ∃ P, Snag t P := by
  obtain ⟨P,g,m⟩ := h.lines
  refine ⟨P,g,?_⟩
  intro X k
  have d : shadeTag X t = untilAt false (fun i => X i = true) t := by
    funext i
    unfold shadeTag untilAt
    split <;> rfl
  rw [d]
  exact m _ k

def arcTag (t : Deca) (i j : Fin 10) : Tag :=
  fun v => decide ((t v).1 ≠ (t i).1 ∧
    ((i < v ∧ v < j) ∨ (j < i ∧ (i < v ∨ v < j))))

lemma Lines.protected (h : Lines t P) (e : P i j) : intactTag P (arcTag t i j) := by
  intro v w g m
  simp only [arcTag,decide_eq_true_eq] at m ⊢
  have c : (t w).1 ≠ (t i).1 := fun d => m.1 ((h.bit g).trans d)
  refine ⟨c,?_⟩
  rcases m.2 with a|⟨d,vv⟩
  · have b := h.inside e g ⟨a.1,a.2,m.1⟩
    exact .inl ⟨b.1,b.2.1⟩
  right
  refine ⟨d,?_⟩
  by_contra no
  have p : j < w := by
    have ne : j ≠ w := fun d => c (by rw [← d]; exact (h.bit e).symm)
    omega
  have q : w < i := by
    have ne : w ≠ i := fun d => c (by rw [d])
    omega
  have b := h.inside (h.disk.eqv.symm e) (h.disk.eqv.symm g)
    ⟨p,q,fun r => c (r.trans (h.bit e).symm)⟩
  exact vv.elim (fun r => (not_lt.mpr r.le) b.2.1) (fun r => (not_lt.mpr r.le) b.1)

lemma Snag.escape (h : Snag t P) (d : ¬ Stalled (shadeTag X t)) :
    ∃ i j, X i = true ∧ X j = false ∧ P i j := by
  by_contra b
  apply d
  apply h.trap
  intro i j e a
  cases y : X j
  · exact (b ⟨_,_,a,y,e⟩).elim
  · rfl

lemma Snag.halt (h : Snag t P) (g : P i j) (e : arcTag t i j = X) :
    Stalled (shadeTag X t) := by
  rw [← e]
  exact h.trap _ (h.protected g)

abbrev brackets (t : Deca) (X Y Z : Tag) :=
  ∀ i j, X i = true → X j = false → (t i).1 = (t j).1 →
    (∀ v, arcTag t i j v = Y v) ∨ (∀ v, arcTag t i j v = Z v) ∨
    (∀ v, arcTag t j i v = Y v) ∨ (∀ v, arcTag t j i v = Z v)

theorem pivot_run (b : brackets t X Y Z)
    (p : ¬Stalled (shadeTag X t)) (q : ¬Stalled (shadeTag Y t))
    (r : ¬Stalled (shadeTag Z t)) : ¬Stalled t := by
  intro a
  obtain ⟨_,h⟩ := a.snag
  obtain ⟨i,j,u,v,g⟩ := h.escape p
  rcases b i j u v (h.bit g) with d|d|d|d
  · exact q (h.halt g (funext d))
  · exact r (h.halt g (funext d))
  · exact q (h.halt (h.disk.eqv.symm g) (funext d))
  · exact r (h.halt (h.disk.eqv.symm g) (funext d))


end Frontier

end Xinghan.Plane
