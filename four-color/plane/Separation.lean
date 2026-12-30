import Doors

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


def CompleteWithin (R : V → V → Prop) (K : Finset V) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, x ≠ y → R x y

variable {K S : Finset V}

lemma match_names {A : Type} {f g : V → A} (hf : Set.InjOn f ↑K) (hg : Set.InjOn g ↑K) :
    ∃ p : A → A, Injective p ∧ ∀ i ∈ K, p (g i) = f i := by
  induction K using Finset.induction_on with
  | empty => exact ⟨id,injective_id,by simp⟩
  | @insert a K n ih =>
    have add : ∀ i ∈ K, i ∈ insert a K := fun _ t => Finset.mem_insert_of_mem t
    have ha : a ∈ insert a K := Finset.mem_insert_self _ _
    obtain ⟨p,hp,ok⟩ := ih (fun _ hi _ hj e => hf (add _ hi) (add _ hj) e)
      (fun _ hi _ hj e => hg (add _ hi) (add _ hj) e)
    refine ⟨Equiv.swap (p (g a)) (f a) ∘ p, (Equiv.swap _ _).injective.comp hp,?_⟩
    intro i h
    rcases Finset.mem_insert.mp h with rfl|hi
    · exact Equiv.swap_apply_left _ _
    · have ne : i ≠ a := fun e => n (e ▸ hi)
      have h1 : p (g i) ≠ p (g a) := fun e => ne (hg (add i hi) ha (hp e))
      have h2 : p (g i) ≠ f a := fun e => ne (hf (add i hi) ha ((ok i hi).symm.trans e))
      exact (Equiv.swap_apply_of_ne_of_ne h1 h2).trans (ok i hi)

lemma clique_names {A : Type} {x : V} {f : V → A} (e : CompleteWithin R K)
    (hx : x ∉ K) (hf : ProperOn (omitAt R x) f) : Set.InjOn f ↑K := by
  intro i hi j hj t
  by_contra ne
  exact hf i j ⟨fun p => hx (p ▸ (show i ∈ K from hi)),fun p => hx (p ▸ (show j ∈ K from hj)),
    e i hi j hj ne⟩ t

/-- A separating clique would let the two colourings agree by renaming.
    Only the neighbours seen from the inside need to be matched. -/
theorem clique_barrier (z : CriticalNet R S) {U : Finset V} {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (xu : x ∈ U) (yu : y ∉ U) (conn : CompleteWithin R K)
    (nx : x ∉ K) (ny : y ∉ K)
    (exit : ∀ i ∈ U, ∀ j, j ∉ U → R i j → j ∈ K) : False := by
  obtain ⟨f,hf⟩ := on_omission z hx
  obtain ⟨g,hg⟩ := on_omission z hy
  obtain ⟨p,hp,ok⟩ := match_names (clique_names conn nx hf) (clique_names conn ny hg)
  let c := fun i => if i ∈ U then p (g i) else f i
  have cross (i j : V) (a : i ∈ U) (b : j ∉ U) (r : R i j) : c i ≠ c j := by
    have hj := exit _ a _ b r
    have ni : i ≠ y := fun t => yu (t ▸ a)
    have nj : j ≠ y := fun t => ny (t ▸ hj)
    simp only [c,ite_eq_left a,ite_eq_right b,←ok j hj]
    exact fun e => hg _ _ ⟨ni,nj,r⟩ (hp e)
  apply z.failure
  refine ⟨c,fun i j r => ?_⟩
  by_cases a : i ∈ U <;> by_cases b : j ∈ U
  · simp only [c,ite_eq_left a,ite_eq_left b]
    exact fun e => hg i j ⟨fun t => yu (t ▸ a),fun t => yu (t ▸ b),r⟩ (hp e)
  · exact cross i j a b r
  · exact (cross j i b a (z.simple.back _ _ r)).symm
  · simp only [c,ite_eq_right a,ite_eq_right b]
    exact hf i j ⟨fun t => a (t.symm ▸ xu),fun t => b (t.symm ▸ xu),r⟩

end Xinghan.Plane
