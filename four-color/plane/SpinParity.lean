import SpinHalves

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

variable {a b c d i x y : V} {T : Tables V} {f g : V → Hue}

variable [Fintype V]

lemma changeA_line (R : V → V → Prop) (a b : V) (f : V → Hue) :
    tally (low (f a) (f b)) + tally (dark R a b f ∧ f a = f b) =
    tally (agreeHere (f a) (f b)) +
    tally (agreeHere (changeA R a f a) (changeA R a f b)) +
    tally (dark R a b f ∧ f a ≠ f b) := by
  have live : band R a a f := connect_refl _
  rw [show changeA R a f a = invert false (f a) from ite_eq_left live]
  by_cases e : band R a b f
  · rw [show changeA R a f b = invert false (f b) from ite_eq_left e]
    have j : (f a).1 = (f b).1 := chain_value (p:=firstMap f) e
    have inj : invert false (f a) = invert false (f b) ↔ f a = f b :=
      (show Function.Involutive (invert false) from invert_twice false).injective.eq_iff
    by_cases p : f a = f b <;> by_cases r : (f b).1 = false <;>
      simp only [dark,e,agreeHere,inj,low,show (invert false (f a)).1 = (f a).1 from rfl,
        show (invert false (f b)).1 = (f b).1 from rfl,j,r,p,tally] <;> simp_all
  · rw [show changeA R a f b = f b from ite_eq_right e]
    have g (u v : Hue) : tally (low u v) =
        tally (agreeHere u v) + tally (agreeHere (invert false u) v) := by
      obtain ⟨p,q⟩ := u
      obtain ⟨r,s⟩ := v
      cases p <;> cases q <;> cases r <;> cases s <;> simp [low,agreeHere,tally,invert]
    simp only [dark,e,false_and,tally_no (not_false),add_zero]
    exact g _ _

omit [Fintype V] in
lemma sum_pick (P Q : (V → Hue) → Prop) [DecidablePred P] [DecidablePred Q] (T : Tables V) :
    (∑ f ∈ T, tally (P f ∧ Q f)) = ((T.filter P).filter Q).card := by
  rw [Finset.filter_filter]
  have h : (∑ _f ∈ T.filter (fun g => P g ∧ Q g), (1 : ℕ)) =
      (T.filter (fun g => P g ∧ Q g)).card := by simp
  rw [Finset.sum_filter] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro f _
  by_cases e : P f ∧ Q f
  · rw [tally_yes e,ite_eq_left e]
  rw [tally_no e,ite_eq_right e]

lemma path_split (m : Flexible (allEdges R) T) (a b : V) :
    darkBoth T a b + sCount R T a b = 2 * darkEq T a b + dCount R T a b := by
  have q := stable_set T (changeA R a) (changeA_twice R a)
    (fun _ t => changeA_member m a t) (fun f => tally (agreeHere (f a) (f b)))
  have e := Finset.sum_congr (s₁:=T) rfl (fun f _ => changeA_line R a b f)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    q,←two_mul,sum_pick (dark R a b) (fun f => f a = f b),
    sum_pick (dark R a b) (fun f => f a ≠ f b)] at e
  exact e

theorem pair_identity (m : Flexible (allEdges R) T) (a b : V) :
    T.card + 6 * sCount R T a b = 4 * coinc T a b + 6 * dCount R T a b := by
  obtain ⟨h,k⟩ := halve m a b
  have x := path_split m a b
  have y := three_equal m a b
  omega

end Spin

end Xinghan.Plane
