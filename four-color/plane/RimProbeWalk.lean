import RimProbeInterlace

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {P : Fin n → Fin n → Prop}
variable {m : V → V}

def rimTouch (u : Fin n → V) (v : V) := ∃ j, u j = v

def rimChord (R L : V → V → Prop) (m : V → V) (u : Fin n → V) (i j : Fin n) :=
  quotientAdj R m (u i) (u j) ∧ connect L (u i) (u j)

lemma chord_path (p : connect (rimChord R L m u) a b) : connect L (u a) (u b) := by
  induction p with
  | refl => exact connect_refl _
  | tail _ h ih => exact connect_trans ih h.2

lemma path_chord (inj : Injective u) (sub : ∀ i j, L i j → R i j)
    (sym : Equivalence (connect L)) (o : RootedMap R L (rimTouch u) m)
    (t : ∀ i j, rimTouch u i → connect L i j → rimTouch u (m j))
    (p : connect L (u a) (u b)) : connect (rimChord R L m u) a b := by
  have go {w : V} (q : connect L (u a) w) :
      ∃ j, m w = u j ∧ connect (rimChord R L m u) a j := by
    induction q with
    | refl => exact ⟨_,o.fix _ ⟨a,rfl⟩,connect_refl _⟩
    | @tail v w d e ih =>
      obtain ⟨i,r,k⟩ := ih
      obtain ⟨j,s⟩ := t _ w ⟨a,rfl⟩ (connect_trans d (connect_of_rel e))
      refine ⟨j,s.symm,?_⟩
      by_cases val : i = j
      · exact val ▸ k
      have c : connect L (u i) (u j) := by
        rw [← r,s]
        exact sym.trans (o.path v) (sym.trans (connect_of_rel e) (sym.symm (o.path w)))
      exact connect_trans k (connect_of_rel
        ⟨⟨fun l => val (inj l),v,w,sub v w e,r,s.symm⟩,c⟩)
  obtain ⟨j,t,q⟩ := go p
  have e : b = j := inj ((o.fix _ ⟨b,rfl⟩).symm.trans t)
  exact e.symm ▸ q

lemma apex_fixed (o : RootedMap R L (rimTouch u) m) (k : ∀ i j, L i j → j ≠ x) :
    m x = x := by
  have h {i j} (p : connect L i j) : j = x → i = x := by
    induction p with
    | refl => exact id
    | tail _ w _ => exact fun e => (k _ _ w e).elim
  exact h (o.path x) rfl

lemma apex_image (hr : Neighbours R) (z : ApexRim R x u)
    (o : RootedMap R L (rimTouch u) m) (k : ∀ i j, L i j → j ≠ x) :
    ApexRim (quotientAdj R m) x u :=
  ⟨z.inj,fun i => fixed_edge hr (apex_fixed o k) (o.fix _ ⟨i,rfl⟩) (z.spoke i),
   fun {i j} e => fixed_edge hr (o.fix _ ⟨i,rfl⟩) (o.fix _ ⟨j,rfl⟩) (z.step e),
   fun {i j} e g => fixed_edge hr (o.fix _ ⟨i,rfl⟩) (o.fix _ ⟨j,rfl⟩) (z.close e g)⟩

end Frontier

end Xinghan.Plane
