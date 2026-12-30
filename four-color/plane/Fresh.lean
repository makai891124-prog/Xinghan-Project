import Pinch

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {A : Type} {S : Finset V} {x a b : V}

def ProperOn (R : V → V → Prop) (f : V → A) := ∀ i j, R i j → f i ≠ f j

def CanUse (R : V → V → Prop) (A : Type) := ∃ f : V → A, ProperOn R f

def resetAt (f : V → A) (x : V) (t : A) (v : V) := if v = x then t else f v

lemma restore_vertex (hr : Neighbours R) (hs : CoversNames R S)
    {f : V → A} (hf : ProperOn (omitAt R x) f) {a : A}
    (absent : a ∉ (friends R S x).image f) : ProperOn R (resetAt f x a) := by
  intro i j e
  have hn := hr.diff _ _ e
  by_cases l : i = x
  · subst i
    rw [resetAt,resetAt,ite_eq_left rfl,ite_eq_right hn.symm]
    intro t
    exact absent (Finset.mem_image.mpr ⟨j,friend_mem.mpr ⟨(hs _ _ e).2,e⟩,t.symm⟩)
  by_cases r : j = x
  · subst j
    rw [resetAt,resetAt,ite_eq_right l,ite_eq_left rfl]
    intro t
    exact absent (Finset.mem_image.mpr ⟨i,friend_mem.mpr ⟨(hs _ _ e).1,hr.back _ _ e⟩,t⟩)
  rw [resetAt,resetAt,ite_eq_right l,ite_eq_right r]
  exact hf _ _ ⟨l,r,e⟩

lemma fresh_name [Fintype A] (hr : Neighbours R) (hs : CoversNames R S)
    {f : V → A} (hf : ProperOn (omitAt R x) f)
    (space : ((friends R S x).image f).card < Fintype.card A) : CanUse R A := by
  rw [←Finset.card_univ] at space
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card space
  exact ⟨_,restore_vertex hr hs hf ha⟩

lemma repeat_neighbour (hr : Neighbours R) (gap : ¬R a b)
    (c : CanUse (quotientAdj R (pinch x a b)) A) :
    ∃ f : V → A, ProperOn (omitAt R x) f ∧ f a = f b := by
  obtain ⟨z,hz⟩ := c
  refine ⟨z ∘ pinch x a b,?_,?_⟩
  · rintro i j ⟨ni,nj,e⟩
    exact hz _ _ ⟨pinch_keeps hr ni nj gap e,i,j,e,rfl,rfl⟩
  · simp only [comp_apply,pinch_eq,or_true,ite_true]
    split <;> rfl

lemma save_one [Fintype A] (hr : Neighbours R) (hs : CoversNames R S)
    (ha : a ∈ friends R S x) (hb : b ∈ friends R S x) (ne : a ≠ b)
    (gap : ¬R a b) (deg : (friends R S x).card ≤ Fintype.card A)
    (c : CanUse (quotientAdj R (pinch x a b)) A) : CanUse R A := by
  obtain ⟨f,hf,t⟩ := repeat_neighbour hr gap c
  apply fresh_name hr hs hf
  have strict : ((friends R S x).image f).card ≠ (friends R S x).card := by
    intro e
    exact ne ((Finset.card_image_iff.mp e) ha hb t)
  exact lt_of_lt_of_le (lt_of_le_of_ne Finset.card_image_le strict) deg

end Xinghan.Plane
