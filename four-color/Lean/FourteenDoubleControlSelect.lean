import FourteenDoubleControlRelation

/-! 要看清图形，需要每个外点都被至少一处许可的标架排除。选择函数只负责抽取这些见证。 -/

namespace Xinghan.Joint.DoubleControl

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}

variable {X F I : Type} {K : F → X → Prop} {S T : X → Prop} {A B : F → Prop}

def resolves (K : F → X → Prop) (S : X → Prop) :=
  ∀ x, ¬S x → ∃ f, permit K S f ∧ ¬K f x

theorem precise : recover K S = S ↔ resolves K S := by
  constructor
  · intro h x e
    apply Classical.byContradiction
    intro z
    apply e
    rw [← h]
    exact fun f a => Classical.byContradiction (fun b => z ⟨f,a,b⟩)
  intro h
  funext x
  exact propext ⟨fun a => Classical.byContradiction fun e => by
    obtain ⟨f,u,k⟩ := h x e
    exact k (a f u),covers _ _ x⟩

def observe (K : F → X → Prop) (φ : I → F) (x : X) := ∀ i, K (φ i) x

theorem chosen (h : resolves K S) :
    ∃ φ : {x // ¬S x} → F, (∀ i, permit K S (φ i)) ∧ observe K φ = S := by
  let φ := fun i : {x // ¬S x} => Classical.choose (h i.val i.property)
  have u (i : {x // ¬S x}) : permit K S (φ i) ∧ ¬ K (φ i) i.val :=
    Classical.choose_spec (h i.val i.property)
  refine ⟨φ,fun i => (u i).1,?_⟩
  funext x
  exact propext ⟨fun a => Classical.byContradiction fun e => (u ⟨x,e⟩).2 (a ⟨x,e⟩),
    fun e i => (u i).1 x e⟩

theorem resolved_by (K : F → X → Prop) (φ : I → F) :
    recover K (observe K φ) = observe K φ := by
  funext x
  exact propext ⟨fun h i => h (φ i) (fun _ s => s i),covers _ _ _⟩

theorem sampling (K : F → X → Prop) (φ : I → F) :
    observe K φ = S ↔ (∀ i, permit K S (φ i)) ∧
      (∀ x, ¬S x → ∃ i, ¬K (φ i) x) := by
  constructor
  · rintro rfl
    refine ⟨fun i _ e => e i,?_⟩
    intro x k
    exact Classical.byContradiction fun j =>
      k (fun i => Classical.byContradiction fun h => j ⟨i,h⟩)
  rintro ⟨a,b⟩
  funext x
  exact propext ⟨fun e => Classical.byContradiction fun k => by
    obtain ⟨i,t⟩ := b x k
    exact t (e i),fun e i => a i x e⟩

theorem order {J : Type} {φ : I → F} {ψ : J → F}
    (u : ∀ i, ∃ j, φ i = ψ j) (v : ∀ j, ∃ i, φ i = ψ j) :
    observe K φ = observe K ψ := by
  funext x
  apply propext
  constructor
  · intro h j
    obtain ⟨i,e⟩ := v j
    rw [← e]
    exact h i
  intro h i
  obtain ⟨j,e⟩ := u i
  rw [e]
  exact h j

theorem grouped (S : I → X → Prop) (e : ∀ i, recover K (S i) = S i) :
    (fun x => ∃ i, kept K (permit K (S i)) x) = (fun x => ∃ i, S i x) := by
  have h : ∀ i, kept K (permit K (S i)) = S i := e
  simp only [h]

end Xinghan.Joint.DoubleControl
