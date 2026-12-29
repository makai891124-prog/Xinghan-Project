import CutLaw

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}

variable {u : D → Fifth} {s : D → Bool}


def atVoice (G : Hypermap D) (u : D → Fifth) (p : Site G) : Fifth :=
  voice G u (atSite G p)

variable [Fintype D]

def regionCount (G : Hypermap D) (u : D → Fifth) (U : Site G → Prop) (a : Fifth) : ℤ :=
  ((Finset.univ.filter (fun p => U p ∧ atVoice G u p = a)).card : ℤ)

def imbalance (G : Hypermap D) (u : D → Fifth) (U : Site G → Prop) (a : Fifth) : ℤ :=
  regionCount G u U a - regionCount G u U (-a)

lemma count_hits (G : Hypermap D) (u : D → Fifth) (U : Site G → Prop) (a : Fifth) :
    (∑ p, if U p then signedHit a (atVoice G u p) else 0) = imbalance G u U a := by
  unfold imbalance regionCount
  rw [←Finset.sum_boole,←Finset.sum_boole,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : U p <;> simp [signedHit,hp]

/-- Integer, not modular, conservation at every cut. The signs at
    distinct nodes are read from the same mod-five gradient. -/
theorem five_cut (h : G.PlainCubic) (hu : Flow5 G u) (U : Site G → Prop) (a : Fifth) :
    (∑ x, if exiting G U x then intensity a (u x) else 0) =
      5 * imbalance G u U a := by
  have hh := cut_formula h (fun x => intensity a (u x)) (by
    intro x
    rw [hu.edge,intensity_flip]) U
  rw [←hh,←count_hits,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases e : U p
  · rw [ite_eq_left e,ite_eq_left e]
    exact node_transfer hu a (atSite G p)
  · simp [e]

theorem all_balanced (h : G.PlainCubic) (hu : Flow5 G u) (a : Fifth) :
    regionCount G u (fun _ => True) a = regionCount G u (fun _ => True) (-a) := by
  have he := five_cut h hu (fun _ => True) a
  simp only [exiting,not_true_eq_false,and_false,ite_false,Finset.sum_const_zero,
    imbalance] at he
  omega

lemma one_two_weights : ∀ x : Fifth,
    2 * intensity 1 x + intensity 2 x = 5 * signedHit 1 x := by decide

lemma two_one_weights : ∀ x : Fifth,
    -intensity 1 x + 2 * intensity 2 x = 5 * signedHit 2 x := by decide

def outNet (G : Hypermap D) (u : D → Fifth) (U : Site G → Prop) (a : Fifth) : ℤ :=
  ∑ x, if exiting G U x then signedHit a (u x) else 0

theorem border_one (h : G.PlainCubic) (hu : Flow5 G u) (U : Site G → Prop) :
    outNet G u U 1 = 2 * imbalance G u U 1 + imbalance G u U 2 := by
  have e : 2 * (∑ x, if exiting G U x then intensity 1 (u x) else 0) +
        (∑ x, if exiting G U x then intensity 2 (u x) else 0) = 5 * outNet G u U 1 := by
    unfold outNet
    rw [Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h0 : exiting G U x <;> simp [h0,one_two_weights]
  rw [five_cut h hu,five_cut h hu] at e
  omega

theorem border_two (h : G.PlainCubic) (hu : Flow5 G u) (U : Site G → Prop) :
    outNet G u U 2 = -imbalance G u U 1 + 2 * imbalance G u U 2 := by
  have e : -(∑ x, if exiting G U x then intensity 1 (u x) else 0) +
        2 * (∑ x, if exiting G U x then intensity 2 (u x) else 0) = 5 * outNet G u U 2 := by
    unfold outNet
    rw [←Finset.sum_neg_distrib,Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h0 : exiting G U x <;> simp [h0,two_one_weights]
  rw [five_cut h hu,five_cut h hu] at e
  omega

end Xinghan.Plane
