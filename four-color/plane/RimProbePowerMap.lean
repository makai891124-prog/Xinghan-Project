import RimProbePowerOne

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {I : Type} {a b c d : Hue} {f : (I → Hue) → Hue} {x y : I → Hue}

variable {J V : Type} {P : J → V} {A : I → J → Hue} {R : V → V → Prop}

/-- The column of a chosen position, read across all prescribed words. -/
def powerPin (A : I → J → Hue) (j : J) : I → Hue := fun i => A i j

def hasWord (R : V → V → Prop) (P : J → V) (w : J → Hue) :=
  ∃ g, Kempe.Proper R g ∧ g ∘ P = w

theorem power_word_iff [Fintype I] (A : I → J → Hue) (w : J → Hue) :
    hasWord allApart (powerPin A) w ↔ ∃ i, ∃ σ : Hue → Hue, Injective σ ∧ σ ∘ A i = w := by
  constructor
  · rintro ⟨g,k,rfl⟩
    have d : combines g := fun _ _ v => k v
    obtain ⟨i,t⟩ := d.project
    exact ⟨i,_,d.one,funext fun j => (t (powerPin A j)).symm⟩
  rintro ⟨i,σ,h,rfl⟩
  exact ⟨fun v => σ (v i),fun _ _ e => h.ne (e i),rfl⟩

theorem power_map_iff (R : V → V → Prop) (P : J → V) (A : I → J → Hue) :
    (∀ i, hasWord R P (A i)) ↔
      ∃ g : V → I → Hue, (∀ ⦃a b⦄, R a b → allApart (g a) (g b)) ∧
        g ∘ P = powerPin A := by
  constructor
  · intro h
    unfold hasWord at h
    choose f d t using h
    exact ⟨fun v i => f i v,fun _ _ r i => d i r,
      funext fun j => funext fun i => congrFun (t i) j⟩
  rintro ⟨g,a,w⟩ i
  exact ⟨fun v => g v i,fun _ _ r => a r i,funext fun j => congrFun (congrFun w j) i⟩

theorem allApart.simple [Nonempty I] : Neighbours (allApart (I:=I)) := by
  refine ⟨fun _ _ e i => (e i).symm,fun _ _ e v => ?_⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  exact e i (congrFun v i)
end Frontier

end Xinghan.Plane
