import Journeys

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}


inductive Street (G : Hypermap D) (take : D → Prop) (w : D → ℤ) : D → D → ℤ → Prop
  | cross (x : D) : take x → Street G take w x (G.edge x) (w x)
  | along (x : D) : Street G take w x (G.face x) 0
  | back (x : D) : Street G take w (G.face x) x 0

lemma street_bound {take : D → Prop} {w p : D → ℤ} :
    Permits (Street G take w) p ↔
      (∀ x, p (G.face x) = p x) ∧ (∀ x, take x → p x + w x ≤ p (G.edge x)) := by
  constructor
  · intro h
    refine ⟨fun x => ?_,fun x hx => h _ _ _ (.cross x hx)⟩
    have e := h _ _ _ (.along x)
    have f := h _ _ _ (.back x)
    omega
  · rintro ⟨h,e⟩ x y v l
    cases l with
    | cross z hz => exact e _ hz
    | along z => rw [h,add_zero]
    | back z => rw [h,add_zero]

theorem street_paths [Finite D] {take : D → Prop} {w : D → ℤ} (h : G.Plain)
    (sym : ∀ x, take x → take (G.edge x)) :
    Nonpositive (Street G take w) ↔
      ∃ p : D → ℤ, (∀ x, p (G.face x) = p x) ∧
          (∀ x, take x → p x + w x ≤ p (G.edge x)) := by
  have rev : ReverseExists (Street G take w) := by
    intro x y v e
    cases e with
    | cross z hz =>
      have hv : Street G take w (G.edge x) (G.edge (G.edge x)) (w (G.edge x)) :=
        .cross _ (sym x hz)
      rw [G.plain_eq h] at hv
      exact ⟨_,hv⟩
    | along z => exact ⟨_,.back _⟩
    | back z => exact ⟨_,.along _⟩
  rw [←journey_potential rev]
  exact exists_congr fun _ => street_bound

def unitWeight (a : Fifth) : ℤ := if a = 1 then 1 else -1

def shortCircuit (G : Hypermap D) (u : D → Fifth) :=
  Street G (fun x => ¬Long5 (u x)) (fun x => unitWeight (u x))

lemma unit_cases : ∀ a : Fifth, a ≠ 0 → ¬Long5 a → a = 1 ∨ a = -1 := by
  unfold Long5
  decide

variable {u : D → Fifth} {z : D → ℤ}

lemma unit_permits (hu : Flow5 G u) (he : UnitLift G u z) :
    Permits (shortCircuit G u) z := by
  apply street_bound.mpr
  refine ⟨he.1,fun x hx => ?_⟩
  rcases unit_cases _ (hu.active x) hx with e|e
  · rw [he.2.1 x e,e]
    simp [unitWeight]
  · rw [he.2.2 x e,e]
    simp [unitWeight,show (-1:Fifth) ≠ 1 by decide,sub_eq_add_neg]

theorem short_return [Fintype D] {c : D → Fifth} (hp : G.Planar) (h : G.PlainCubic)
    (hc : Five G c) :
    (∃ b, SplitShort G (diff5 G c) b) ↔ Nonpositive (shortCircuit G (diff5 G c)) := by
  have hu := flow_gradient h hc
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨a,ha,_⟩ := exact_short hp h hc hs
    exact bounded_journeys (unit_permits hu ha)
  · intro he
    obtain ⟨p,hf,hs⟩ := (street_paths (w:=fun x => unitWeight (diff5 G c x))
      (take:=fun x => ¬Long5 (diff5 G c x)) h.plain
      (fun x => by rw [hu.edge,long_neg]; exact id)).mp he
    refine ⟨parityBit ∘ p, fun x => congrArg parityBit (hf x), ?_⟩
    intro x hx
    have left := hs x hx
    have right := hs (G.edge x) (by rw [hu.edge,long_neg]; exact hx)
    rw [G.plain_eq h.plain,hu.edge] at right
    simp only [comp_apply,parityBit,ne_eq,decide_eq_decide]
    rcases unit_cases _ (hu.active x) hx with e|e <;>
      simp only [unitWeight,e,neg_neg,ite_true,ite_false,show (-1:Fifth) ≠ 1 by decide] at left right <;>
      omega

end Xinghan.Plane
