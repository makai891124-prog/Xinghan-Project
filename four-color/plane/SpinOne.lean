import SpinLinked

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

variable {I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {a b : Bool} {J : I → Prop} {w : I → Hue}

variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T U : Tables V} {f : V → Hue} {p : V → Bool} {t : List I}

lemma plane_pair : ∀ (b : Bool) (a c : Hue),
    lane b a = lane b c ↔ c = a ∨ c = invert b a := by decide

lemma exchange_pair : ∀ (b : Bool) (a c : Hue), lane b a = lane b c →
    Kempe.flip a (invert b a) c = invert b c := by decide

variable [Fintype V] {x y : V}

theorem single_link :
    sameChain (allEdges R) (lane b ∘ f) x y ↔
      Kempe.Link R f (f x) (invert b (f x)) x y := by
  constructor
  · intro s
    induction s with
    | refl => exact .start (.inl rfl)
    | tail t e ih =>
      exact ih.step (via_all.mp (edge_same.mp e).1)
        ((plane_pair _ _ _).mp (chain_value (p:=lane b ∘ f) (connect_trans t (connect_of_rel e))))
  · intro e
    induction e with
    | start => exact connect_refl _
    | step m edge h ih =>
      have u := (plane_pair _ _ _).mpr m.ends
      have v := (plane_pair _ _ _).mpr h
      exact connect_trans ih (connect_of_rel
        (edge_same.mpr ⟨via_all.mpr edge,u.symm.trans v⟩))

theorem single_switch_eq (R : V → V → Prop) (b : Bool) (f : V → Hue) (x : V) :
    untilAt b (sameChain (allEdges R) (lane b ∘ f) x) f =
      Kempe.switchAt R f (f x) (invert b (f x)) x := by
  funext y
  by_cases e : sameChain (allEdges R) (lane b ∘ f) x y
  · rw [untilAt,ite_eq_left e,Kempe.switchAt,Kempe.paint_in (single_link.mp e)]
    exact (exchange_pair _ _ _ (chain_value (p:=lane b ∘ f) e)).symm
  · rw [untilAt,ite_eq_right e,Kempe.switchAt,Kempe.paint_out (mt single_link.mpr e)]

def SingleStable (E : Finset (V × V)) (T : Tables V) :=
  ∀ b, ∀ f ∈ T, ∀ x, untilAt b (sameChain E (lane b ∘ f) x) f ∈ T

omit [Fintype V] in
lemma lane_unchanged (b : Bool) (L : V → Prop) (f : V → Hue) :
    lane b ∘ untilAt b L f = lane b ∘ f := by
  funext x
  simp only [comp_apply,untilAt]
  split <;> simp [lane_invert]

end Spin

end Xinghan.Plane
