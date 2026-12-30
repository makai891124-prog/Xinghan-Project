import RimProbeOdd

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {f : V → Hue}
variable {u : Fin 10 → V} {P : Fin 10 → Fin 10 → Prop}


variable {t : Deca}

def striped := (ten q0 q2 q0 q2 q0 q2 q0 q2 q0 q2)

lemma stripes_join (h : Snag striped P) : P 5 9 := by
  by_contra n
  let X : Tag := fun i => decide (P 5 i)
  have g : intactTag P X := by
    intro i j e r
    exact decide_eq_true (h.disk.eqv.trans (of_decide_eq_true r) e)
  have even (i : Fin 10) (v : striped i = q0) : shadeTag X striped i = q0 := by
    have k : ¬P 5 i := fun t => (by decide : (striped 5).1 ≠ q0.1)
      ((h.bit t).trans (congrArg Prod.fst v))
    simp [shadeTag,X,v,k]
  have odd (i : Fin 10) (v : striped i = q2) : shadeTag X striped i ≠ q0 := by
    unfold shadeTag
    rw [v]
    split
    · exact (by decide : invert false q2 ≠ q0)
    · exact (by decide : q2 ≠ q0)
  have y := (h.trap _ g).same_odds (a:=q0)
    ⟨even 0 rfl,even 2 rfl,even 4 rfl,even 6 rfl,even 8 rfl⟩
    ⟨odd 1 rfl,odd 3 rfl,odd 5 rfl,odd 7 rfl,odd 9 rfl⟩
  have d := y.2.2.1.trans y.2.2.2
  simp only [shadeTag,X,h.disk.eqv.refl,decide_true,ite_true,n,decide_false,
    Bool.false_eq_true,ite_false] at d
  exact (by decide : invert false (striped 5) ≠ striped 9) d

theorem striped_exit : ¬Stalled striped := by
  intro b
  obtain ⟨P,h⟩ := b.snag
  have v := h.trap _ (h.protected (stripes_join h))
  have k := v.renamed (perm6 q0 q3 q2 q1 (palette q0 q3 q2 q1) ⟨rfl,rfl,rfl,rfl⟩)
  apply pass0202023232
  exact k.change_ten (ten_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

theorem anchored_exit {a : Hue} (p : anchors t a) (e : separatedOdds t a) :
    ¬ Stalled t := by
  intro h
  obtain ⟨v,w,x,y⟩ := h.same_odds p e
  obtain ⟨σ,i,j⟩ := name_two a (t 1) e.1.symm
  let τ := σ.trans (perm6 q0 q2 q1 q3 (palette q0 q2 q1 q3) ⟨rfl,rfl,rfl,rfl⟩)
  have r : τ a = q0 := by unfold τ; rw [Equiv.trans_apply,i];rfl
  have s : τ (t 1) = q2 := by unfold τ;rw [Equiv.trans_apply,j];rfl
  have l : τ ∘ t = striped := by
    obtain ⟨a₁,b,c,d,g⟩ := p
    apply ten_ext <;>
      simp only [comp_apply,a₁,b,c,d,g,← y,← x,← w,← v,r,s] <;> rfl
  exact striped_exit ((h.renamed τ).change_ten l)

end Frontier

end Xinghan.Plane
