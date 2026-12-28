import FourteenJointHitRelation

/-! 全部图形都可恢复，当且仅当每一点有一对能把它单独确定的观测。 -/

namespace Xinghan.Joint.JointHit

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
variable {X F I : Type} {K : F → X → Prop} {S T : X → Prop} {A B : F × F → Prop}
  {p q : X} {f g : F} {φ : I → F}

theorem all_sets (K : F → X → Prop) :
    (∀ S T : X → Prop, hits K S = hits K T → S = T) ↔ separates K := by
  constructor
  · intro h p
    apply Classical.byContradiction
    intro n
    let T := fun x => x ≠ p
    have e : hits K T = hits K (fun _ => True) := by
      funext z
      apply propext
      refine ⟨less (fun _ _ => trivial) z,?_⟩
      rintro ⟨q,_,u,w⟩
      by_cases a : q = p
      · subst q
        apply Classical.byContradiction
        intro j
        refine n ⟨z.1,z.2,u,w,fun q U W => ?_⟩
        exact Classical.byContradiction fun b => j ⟨q,b,U,W⟩
      exact ⟨q,a,u,w⟩
    have z : T p := by rw [h _ _ e]; trivial
    exact z rfl
  intro a S T e
  exact (inverse a S).symm.trans ((congrArg (leaves K) e).trans (inverse a T))

theorem inclusion (a : separates K) :
    (∀ z, hits K S z → hits K T z) ↔ ∀ p, S p → T p := by
  rw [dual,inverse a]

theorem restricted (K : F → X → Prop) (φ : I → F) (S : X → Prop) :
    leaves (fun i => K (φ i)) (hits (fun i => K (φ i)) S) = S ↔
    ∀ p, ¬S p → ∃ i j, K (φ i) p ∧ K (φ j) p ∧ ¬ hits K S (φ i,φ j) := by
  constructor
  · intro h p z
    apply Classical.byContradiction
    intro k
    apply z
    rw [← h]
    exact fun i j u v => Classical.byContradiction fun w => k ⟨i,j,u,v,w⟩
  intro h
  funext p
  apply propext
  refine ⟨?_,basic _ _ p⟩
  intro e
  apply Classical.byContradiction
  intro n
  obtain ⟨i,j,u,v,w⟩ := h _ n
  exact w (e i j u v)

theorem same_range {I' : Type} {ψ : I' → F}
    (u : ∀ i, ∃ j, φ i = ψ j) (v : ∀ j, ∃ i, φ i = ψ j) (K : F → X → Prop) :
    separates (fun i => K (φ i)) ↔ separates (fun j => K (ψ j)) := by
  constructor
  · intro h p
    obtain ⟨i,k,a,b,c⟩ := h p
    obtain ⟨j,s⟩ := u i
    obtain ⟨l,t⟩ := u k
    exact ⟨j,l,by simpa only [pins,← s,← t] using And.intro a (And.intro b c)⟩
  intro h p
  obtain ⟨j,l,a,b,c⟩ := h p
  obtain ⟨i,s⟩ := v j
  obtain ⟨k,t⟩ := v l
  exact ⟨i,k,by simpa only [pins,s,t] using And.intro a (And.intro b c)⟩

end Xinghan.Joint.JointHit
