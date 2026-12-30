import RimProbeThin

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}

variable {R : V → V → Prop} {f g : V → Hue}
variable {a b c d : V} {x y : Hue}

variable [Fintype V]

lemma isolated_site (e : f a = q0) (p : Kempe.Proper R f) (d : allows R a f q1) :
    whole (sameChain (allEdges R) (lane false ∘ f)) (· = a) := by
  rintro _ b t rfl
  induction t with
  | refl => rfl
  | @tail v w _ m ih =>
    subst v
    have l := via_all.mp (edge_same.mp m).1
    rcases (plane_pair false _ _).mp (edge_same.mp m).2 with y|y
    · exact ((proper_diff p l) y.symm).elim
    · rw [e] at y
      exact (d _ l y.symm).elim

lemma move_one (hf : Flexible (allEdges R) T)
    (hr : ∀ σ : Hue ≃ Hue, ∀ f ∈ T, σ ∘ f ∈ T) (v : f ∈ T)
    (p : Kempe.Proper R f) (q : Kempe.Proper R g)
    (far : ∀ c, c ≠ a → f c = g c) : g ∈ T := by
  by_cases z : f a = g a
  · have e : f = g := funext (fun c => by
      by_cases e : c = a
      · exact e.symm ▸ z
      exact far c e)
    exact e ▸ v
  obtain ⟨σ,r,s⟩ := name_two _ _ z
  have m : Kempe.Proper R (σ ∘ f) := fun _ _ j => σ.injective.ne (p j)
  have t : allows R a (σ ∘ f) q1 := by
    intro b d
    have k : b ≠ a := fun e => (proper_diff p d) (congrArg f e.symm)
    rw [comp_apply,far _ k,← s]
    exact σ.injective.ne (proper_diff q d)
  have w := hf false _ (hr σ f v) _ (isolated_site (a:=a) r m t)
  have y : untilAt false (· = a) (σ ∘ f) = σ ∘ g := by
    funext i
    by_cases e : i = a
    · subst i
      rw [untilAt,ite_eq_left rfl,comp_apply,r,comp_apply,s]
      rfl
    rw [untilAt,ite_eq_right e,comp_apply,comp_apply,far _ e]
  rw [y] at w
  have k := hr σ.symm _ w
  rwa [show σ.symm ∘ σ ∘ g = g from funext fun _ => σ.symm_apply_apply _] at k

lemma Patch.one_move (h : Patch (allEdges R) u T) (v : f ∈ T)
    (p : Kempe.Proper R f) (q : Kempe.Proper R g)
    (far : ∀ c, c ≠ a → f c = g c) : g ∈ T := move_one h.flex h.rename v p q far

end Frontier

end Xinghan.Plane
