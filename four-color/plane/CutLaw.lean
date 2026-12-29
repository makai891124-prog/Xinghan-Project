import Intensity

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}

variable {u : D → Fifth} {s : D → Bool}


def atSite (G : Hypermap D) : Site G → D := surjInv (block_surj (frel G.node))

lemma at_site (G : Hypermap D) (p : Site G) : site G (atSite G p) = p :=
  surjInv_eq (block_surj _) _

def divergence (G : Hypermap D) (f : D → ℤ) (p : Site G) : ℤ :=
  let x := atSite G p
  f x + f (G.node x) + f (G.node (G.node x))

def exiting (G : Hypermap D) (U : Site G → Prop) (x : D) : Prop :=
  U (site G x) ∧ ¬U (site G (G.edge x))

variable [Fintype D]

theorem cubic_flags (h : G.Cubic) (x : D) :
    Finset.univ.filter (fun y => site G y = site G x) =
      {x,G.node x,G.node (G.node x)} := by
  ext y
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro he
    have hy : fconnect G.node x y := (block_eq (fconnect_sym G.nodeI) _ _).mp he.symm
    clear he
    induction hy with
    | refl => exact Or.inl rfl
    | tail _ e ih =>
      rw [←e]
      rcases ih with e1|e2|e3
      · exact Or.inr (Or.inl (congrArg G.node e1))
      · exact Or.inr (Or.inr (congrArg G.node e2))
      · exact Or.inl ((congrArg G.node e3).trans (G.cubic_eq h _))
  · rintro (rfl|rfl|rfl) <;> simp only [same_site]

theorem cubic_sum (h : G.Cubic) (f : D → ℤ) (p : Site G) :
    ∑ y ∈ Finset.univ.filter (fun y => site G y = p), f y = divergence G f p := by
  let x := atSite G p
  have he := cubic_flags h x
  have ha : site G x = p := at_site _ _
  rw [ha] at he
  have h1 := (G.cubicP.mp h x (Set.mem_univ _)).2
  have h2 : x ≠ G.node (G.node x) := by
    intro e
    have eq := congrArg G.node e
    rw [G.cubic_eq h] at eq
    exact h1 eq
  have hn : G.node x ≠ G.node (G.node x) := fun e => h1.symm (G.nodeI e)
  have hh : x ∉ ({G.node x,G.node (G.node x)} : Finset D) := by simp [h1.symm,h2]
  rw [he,Finset.sum_insert hh,Finset.sum_pair hn,←add_assoc]
  rfl

theorem sum_divergence (hc : G.Cubic) (f : D → ℤ) (U : Site G → Prop) :
    (∑ p, if U p then divergence G f p else 0) =
      ∑ x, if U (site G x) then f x else 0 := by
  rw [← Finset.sum_fiberwise Finset.univ (site G) (fun x => if U (site G x) then f x else 0)]
  apply Finset.sum_congr rfl
  intro p _
  rw [←cubic_sum hc]
  split
  next hp =>
    apply Finset.sum_congr rfl
    intro y hy
    rw [ite_eq_left (show U (site G y) by rw [(Finset.mem_filter.mp hy).2];exact hp)]
  next hp =>
    symm
    apply Finset.sum_eq_zero
    intro y hy
    rw [ite_eq_right (show ¬ U (site G y) by rw [(Finset.mem_filter.mp hy).2];exact hp)]

theorem internal_cancel (h : G.Plain) (f : D → ℤ) (hf : ∀ x, f (G.edge x) = -f x)
    (U : Site G → Prop) :
    ∑ x, (if U (site G x) ∧ U (site G (G.edge x)) then f x else 0) = 0 := by
  let g := fun x => if U (site G x) ∧ U (site G (G.edge x)) then f x else 0
  have eq : ∑ x, -g x = ∑ x, g x := by
    apply Fintype.sum_bijective G.edge
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨G.edgeI,rfl⟩)
    intro x
    unfold g
    rw [G.plain_eq h,hf]
    by_cases p : U (site G x) <;> by_cases q : U (site G (G.edge x)) <;> simp [p,q]
  rw [Finset.sum_neg_distrib] at eq
  change ∑ x, g x = 0
  omega

/-- Integer cancellation at a cut. One outgoing dart per boundary edge. -/
theorem cut_formula (h : G.PlainCubic) (f : D → ℤ) (hf : ∀ x, f (G.edge x) = -f x)
    (U : Site G → Prop) :
    (∑ p, if U p then divergence G f p else 0) =
      ∑ x, if exiting G U x then f x else 0 := by
  rw [sum_divergence h.cubic]
  suffices hs : (∑ x, if U (site G x) then f x else 0) =
      (∑ x, if exiting G U x then f x else 0) +
        ∑ x, if U (site G x) ∧ U (site G (G.edge x)) then f x else 0 by
    rwa [internal_cancel h.plain f hf U,add_zero] at hs
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases t : U (site G x) <;> by_cases q : U (site G (G.edge x)) <;> simp [exiting,t,q]

end Xinghan.Plane
