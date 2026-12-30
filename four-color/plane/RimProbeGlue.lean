import RimProbeSquareSide

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {R L : V → V → Prop} {a b c d x i j : V} {U S K W : Finset V}
variable {H J : Prop → Prop → Prop}
variable {u : Fin 4 → V} {f g : V → Hue}
variable {Q : V → V → Prop}

def agreeOn {A : Type} (K : Finset V) (f g : V → A) :=
  ∀ i ∈ K, ∀ j ∈ K, f i = f j ↔ g i = g j

/-- Extend the bijection of the colours seen on the separator. -/
lemma agreeOn.align {A : Type} {f g : V → A} (h : agreeOn K f g) :
    ∃ p : A → A, Injective p ∧ ∀ i ∈ K, p (g i) = f i := by
  induction K using Finset.induction_on with
  | empty => exact ⟨id,injective_id,by simp⟩
  | @insert a K _ ih =>
    have add : ∀ i ∈ K, i ∈ insert a K := fun _ t => Finset.mem_insert_of_mem t
    have ha : a ∈ insert a K := Finset.mem_insert_self _ _
    obtain ⟨p,hp,ok⟩ := ih (fun i e j d => h _ (add i e) _ (add j d))
    by_cases q : ∃ i ∈ K, g i = g a
    · obtain ⟨i,k,d⟩ := q
      refine ⟨p,hp,?_⟩
      intro j m
      rcases Finset.mem_insert.mp m with rfl|w
      · exact (congrArg p d.symm).trans ((ok i k).trans ((h _ (add i k) _ ha).mpr d))
      exact ok j w
    refine ⟨Equiv.swap (p (g a)) (f a) ∘ p, (Equiv.swap _ _).injective.comp hp,?_⟩
    intro i t
    rcases Finset.mem_insert.mp t with rfl|k
    · exact Equiv.swap_apply_left _ _
    have t : g i ≠ g a := fun e => q ⟨i,k,e⟩
    have u : p (g i) ≠ f a := fun e => t ((h _ (add _ k) _ ha).mp ((ok i k).symm.trans e))
    exact (Equiv.swap_apply_of_ne_of_ne (hp.ne t) u).trans (ok i k)

theorem glue_fence (z : CriticalNet R S) (h : fence R U K)
    (l : Kempe.Proper (outOf R U) f) (r : Kempe.Proper (outOf R (S \ (U ∪ K))) g)
    (v : agreeOn K f g) : False := by
  obtain ⟨p,q,w⟩ := v.align
  let c := fun i => if i ∈ U then p (g i) else f i
  have n (i : V) (e : i ∈ U) : i ∉ S \ (U ∪ K) :=
    fun t => (Finset.mem_sdiff.mp t).2 (Finset.mem_union_left _ e)
  have cross (i j : V) (a : i ∈ U) (b : j ∉ U) (e : R i j) : c i ≠ c j := by
    have t := h _ a _ b e
    have m : j ∉ S \ (U ∪ K) :=
      fun d => (Finset.mem_sdiff.mp d).2 (Finset.mem_union_right _ t)
    simp only [c,ite_eq_left a,ite_eq_right b,← w j t]
    exact q.ne (r ⟨e,n i a,m⟩)
  apply z.failure
  apply palette_iff.mpr
  refine ⟨c,fun i j e => ?_⟩
  by_cases a : i ∈ U <;> by_cases b : j ∈ U
  · simp only [c,ite_eq_left a,ite_eq_left b]
    exact q.ne (r ⟨e,n i a,n j b⟩)
  · exact cross i j a b e
  · exact (cross j i b a (z.simple.back _ _ e)).symm
  simp only [c,ite_eq_right a,ite_eq_right b]
  exact l ⟨e,a,b⟩

end Frontier

end Xinghan.Plane
