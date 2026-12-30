import FixedPart

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}
open Fin.CommRing
variable {E H : Finset (V × V)}
variable {T : Tables V} {Z : V → Prop} {M : V → Prop}
def thirdZone (R : V → V → Prop) (x i j : V) :=
  j ≠ x ∧ j ≠ i ∧ (R x j ∨ R i j)

lemma zone_blue (g : GapList R x i E)
    (t : thirdRow x i b Z M f) (p : unlike E f) {j : V} (m : thirdZone R x i j) :
    shaded f j ↔ f j = blue := by
  have off : f j ≠ black := by
    intro h
    have r (l : V) (v : R l j) (u : f l = black) : False := by
      rcases g.missing _ _ v with s|s|s|s
      · exact p _ s (u.trans h.symm)
      · exact p _ s (h.trans u.symm)
      · exact m.2.1 s.2
      · exact m.1 s.2
    exact m.2.2.elim (fun e => r _ e t.1) (fun e => r _ e t.2.1)
  exact ⟨fun e => e.resolve_left off,Or.inr⟩

def extraBit (M : V → Prop) (j : V) (p : Prop) (v : V) :=
  if v = j then p else M v

lemma third_refine {j : V} (d : ¬ Z j) (p : Prop) :
    thirdRow x i b (fun v => Z v ∨ v = j) (extraBit M j p) f ↔
    thirdRow x i b Z M f ∧ (shaded f j ↔ p) := by
  constructor
  · rintro ⟨l,r,m,t⟩
    refine ⟨⟨l,r,m,?_⟩,?_⟩
    · intro v h
      have u : v ≠ j := fun e => d (e ▸ h)
      simpa only [extraBit,ite_eq_right u] using t _ (.inl h)
    · simpa [extraBit] using t j (.inr rfl)
  · rintro ⟨⟨l,r,m,t⟩,q⟩
    refine ⟨l,r,m,?_⟩
    rintro v (h|rfl)
    · have u : v ≠ j := fun e => d (e ▸ h)
      simpa only [extraBit,ite_eq_right u] using t _ h
    · simpa [extraBit] using q

variable [Fintype V]

theorem split_coefficient (E : Finset (V × V)) (x i a b : V) (M : V → Prop)
    {j : V} (d : ¬ Z j) :
    thirdCoeff E x i a b Z M =
    thirdCoeff E x i a b (fun v => Z v ∨ v = j) (extraBit M j True) +
    thirdCoeff E x i a b (fun v => Z v ∨ v = j) (extraBit M j False) := by
  simp only [← third_identity,thirdSignal,read_mask,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : shaded f j <;> simp [markRead,third_refine d,h]

theorem mask_lift {Z' : V → Prop} (s : ∀ v, Z v → Z' v)
    (t : thirdCoeff E x i a b Z M ≠ 0) :
    ∃ L, thirdCoeff E x i a b Z' L ≠ 0 := by
  let D := Finset.univ.filter (fun v => Z' v ∧ ¬ Z v)
  have lifts (W : Finset V) (e : W ⊆ D) :
      ∃ L, thirdCoeff E x i a b (fun j => Z j ∨ j ∈ W) L ≠ 0 := by
    induction W using Finset.induction_on with
    | empty =>
      have r : (fun j => Z j ∨ j ∈ (∅ : Finset V)) = Z := by ext; simp
      rw [r]
      exact ⟨M,t⟩
    | @insert j W w ih =>
      obtain ⟨L,p⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) e)
      have no : ¬ (Z j ∨ j ∈ W) := not_or.mpr ⟨(Finset.mem_filter.mp
        (e (Finset.mem_insert_self _ _))).2.2,w⟩
      have r : (fun v => Z v ∨ v ∈ insert j W) = fun v => (Z v ∨ v ∈ W) ∨ v = j := by
        ext; simp only [Finset.mem_insert]; tauto
      rw [r]
      by_contra h
      have q (L : V → Prop) := not_not.mp (not_exists.mp h L)
      exact p (by rw [split_coefficient (Z:=fun v => Z v ∨ v ∈ W) (j:=j) _ _ _ _ _ _ no,q,q,add_zero])
  have r : (fun j => Z j ∨ j ∈ D) = Z' := by
    ext j
    simp only [D,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => h.elim (s j) And.left,fun h => or_iff_not_imp_left.mpr (fun p => ⟨h,p⟩)⟩
  simpa only [r] using lifts D (Finset.Subset.refl _)

end Xinghan.Plane
