import RimProbeMoment

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
open Spin
variable {V I : Type} [LinearOrder I] {i j k l : I}
variable {u : I → V} {E : Finset (V × V)} {T : Tables V}
variable {p : V → Bool} {w : I → Bool} {f : V → Hue}


/-- Reverse the test so that the first two colours are held fixed in full. -/
theorem swap_far (z : diskOrderOn E u) (d : i < j) (e : j < k) (g : k < l)
    (h : alt (p ∘ u) i j k l) :
    let S := swapPart E u k l i p
    ¬S (u i) ∧ ¬S (u j) ∧ ((S (u k) ∧ ¬S (u l)) ∨ (¬S (u k) ∧ S (u l))) := by
  obtain ⟨a,b,c⟩ := h
  simp only [comp_apply] at a b c
  have y := z (sameEdges E p) (Finset.filter_subset _ _)
  have w : ¬sameChain E p (u i) (u j) := fun r => a (chain_value r)
  dsimp only [swapPart]
  split
  next r =>
    exact ⟨fun t => a ((chain_value t).symm.trans c.symm),
      fun t => w (y.flat d e g (y.eqv.symm r) (y.eqv.symm t)),
      .inr ⟨fun t => a (b.trans ((chain_value t).symm.trans c.symm)),connect_refl _⟩⟩
  next r =>
    exact ⟨r,fun t => a (b.trans (chain_value t)),
      .inl ⟨connect_refl _,fun t => a (b.trans ((chain_value t).trans c.symm))⟩⟩

def pins (w : I → Bool) (i j : I) (y : I → Hue) :=
  firstMap y = w ∧ (y i).2 = false ∧ (y j).2 = false

def marked (u : I → V) (T : Tables V) (w : I → Bool) (i j : I) : Tables V :=
  T.filter (fun f => pins w i j (f ∘ u))

theorem pinned_flip (z : diskOrderOn E u) (d : i < j) (e : j < k) (g : k < l)
    (h : alt w i j k l) (b : pins w i j (f ∘ u)) :
    pins w i j (act E u k l i f ∘ u) ∧
    product4 i j k l (act E u k l i f ∘ u) = -product4 i j k l (f ∘ u) := by
  have r : alt (firstMap f ∘ u) i j k l := by
    change alt (firstMap (f ∘ u)) _ _ _ _
    rw [b.1]
    exact h
  have q : firstMap (act E u k l i f ∘ u) = firstMap (f ∘ u) :=
    congrArg (· ∘ u) (act_first E u k l i f)
  obtain ⟨s,t,v⟩ := swap_far z d e g r
  constructor
  · exact ⟨q.trans b.1,by simp only [comp_apply,act,untilAt,ite_eq_right s];exact b.2.1,
      by simp only [comp_apply,act,untilAt,ite_eq_right t];exact b.2.2⟩
  rcases v with ⟨a,c⟩|⟨a,c⟩ <;>
    simp only [product4,comp_apply,act,untilAt,s,t,a,c,ite_true,ite_false,parity_flip] <;>
    ring

theorem pinned_zero (z : diskOrderOn E u) (m : Flexible E T)
    (d : i < j) (e : j < k) (g : k < l) (h : alt w i j k l) :
    ∑ f ∈ marked u T w i j, product4 i j k l (f ∘ u) = 0 := by
  have t (f) (a : f ∈ marked u T w i j) : act E u k l i f ∈ marked u T w i j := by
    obtain ⟨v,b⟩ := Finset.mem_filter.mp a
    exact Finset.mem_filter.mpr ⟨m false f v _ (swap_whole E u k l i (firstMap f)),
      (pinned_flip z d e g h b).1⟩
  have a : (∑ f ∈ marked u T w i j, product4 i j k l (f ∘ u)) =
      ∑ f ∈ marked u T w i j, -product4 i j k l (f ∘ u) := by
    symm
    apply Finset.sum_nbij' _ _ t t (fun _ _ => cancel_act _ _ _ _ _ _)
      (fun _ _ => cancel_act _ _ _ _ _ _)
    intro f v
    exact (pinned_flip z d e g h (Finset.mem_filter.mp v).2).2.symm
  rw [Finset.sum_neg_distrib] at a
  omega

end Frontier

end Xinghan.Plane
