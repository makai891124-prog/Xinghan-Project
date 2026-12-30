import SpinOne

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

variable [Fintype V]

theorem any_union (m : SingleStable E T) : Flexible E T := by
  intro b f mf L h
  let A := sameChain E (lane b ∘ f)
  have q : Equivalence A := symmetric_parts (fun _ _ t => t.symm)
  suffices ∀ s : Finset V, ∀ U : V → Prop, whole A U → (∀ x, U x → x ∈ s) →
      untilAt b U f ∈ T from this Finset.univ L h (fun _ _ => Finset.mem_univ _)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro U _ e
    have t : untilAt b U f = f := by
      funext v
      exact ite_eq_right (fun r => Finset.notMem_empty v (e v r))
    rwa [t]
  | @insert v s _ ih =>
    intro U g l
    by_cases d : U v
    · let B := fun y => U y ∧ ¬A v y
      have c : whole A B :=
        fun _ _ e r => ⟨g e r.1,fun a => r.2 (q.trans a (q.symm e))⟩
      have a : ∀ y, B y → y ∈ s := by
        intro y n
        exact (Finset.mem_insert.mp (l _ n.1)).resolve_left (fun t => n.2 (t ▸ q.refl v))
      have u := m b _ (ih B c a) v
      rw [lane_unchanged] at u
      have t : untilAt b (A v) (untilAt b B f) = untilAt b U f := by
        funext y
        by_cases k : A v y
        · simp [untilAt,k,g k d,B]
        · simp [untilAt,k,B]
      rwa [←t]
    · exact ih U g (fun y n => (Finset.mem_insert.mp (l y n)).resolve_left
        (fun r => d (r ▸ n)))

def swapStep (R : V → V → Prop) (f g : V → Hue) :=
  ∃ (b : Bool) (v : V), g = Kempe.switchAt R f (f v) (invert b (f v)) v

def orbitFrom (R : V → V → Prop) (f : V → Hue) : Tables V :=
  Finset.univ.filter (connect (swapStep R) f)

lemma orbit_flexible (R : V → V → Prop) (f : V → Hue) :
    Flexible (allEdges R) (orbitFrom R f) := by
  apply any_union
  intro b g m v
  rw [single_switch_eq]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,connect_trans (Finset.mem_filter.mp m).2
    (connect_of_rel ⟨b,v,rfl⟩)⟩

omit [Fintype V] in
lemma keeps_proper {g : V → Hue} (t : connect (swapStep R) f g) (m : Kempe.Proper R f) :
    Kempe.Proper R g := by
  induction t with
  | refl => exact m
  | tail _ e ih =>
    obtain ⟨b,v,rfl⟩ := e
    exact Kempe.switchAt_proper ih _ _ _

end Spin

end Xinghan.Plane
