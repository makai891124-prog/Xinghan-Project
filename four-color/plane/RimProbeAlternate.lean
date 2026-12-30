import RimProbeGoal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
open Spin
variable {V I : Type} [LinearOrder I] {i j k l : I}
variable {u : I → V} {E : Finset (V × V)} {T : Tables V}
variable {p : V → Bool} {w : I → Bool} {f : V → Hue}


/-- Hold a projection on the entire rim fixed. -/
def along (u : I → V) (f : V → Hue) (i : I) : Bool := (f (u i)).1

def alt (w : I → Bool) (i j k l : I) :=
  w i ≠ w j ∧ w i = w k ∧ w j = w l

def swapPart (E : Finset (V × V)) (u : I → V) (i j k : I) (p : V → Bool) : V → Prop :=
  if sameChain E p (u i) (u k) then sameChain E p (u j) else sameChain E p (u i)

omit [LinearOrder I] in
lemma swap_whole (E : Finset (V × V)) (u : I → V) (i j k : I) (p : V → Bool) :
    whole (sameChain E p) (swapPart E u i j k p) := by
  intro a b d
  unfold swapPart
  split <;> exact fun q => connect_trans q d

theorem swap_one (z : diskOrderOn E u) (d : i < j) (e : j < k) (g : k < l)
    (h : alt (p ∘ u) i j k l) :
    let S := swapPart E u i j k p
    (S (u i) ∧ ¬ S (u j) ∧ ¬ S (u k) ∧ ¬ S (u l)) ∨
    (¬ S (u i) ∧ S (u j) ∧ ¬ S (u k) ∧ ¬ S (u l)) := by
  obtain ⟨a,b,c⟩ := h
  have y := z (sameEdges E p) (Finset.filter_subset _ _)
  have w : ¬sameChain E p (u i) (u j) := fun r => a (chain_value (p:=p) r)
  simp only [comp_apply] at a b c
  dsimp only [swapPart]
  split
  next r =>
    exact Or.inr ⟨fun t => a (chain_value t).symm,connect_refl _,
      fun t => a (b.trans (chain_value t).symm),
      fun t => w (y.flat d e g r t)⟩
  next r =>
    exact Or.inl ⟨connect_refl _,w,r,fun t => a ((chain_value t).trans c.symm)⟩

def act (E : Finset (V × V)) (u : I → V) (i j k : I) (f : V → Hue) :=
  untilAt false (swapPart E u i j k (firstMap f)) f

omit [LinearOrder I] in
lemma act_first (E : Finset (V × V)) (u : I → V) (i j k : I) (f : V → Hue) :
    firstMap (act E u i j k f) = firstMap f := by
  funext x
  simp only [firstMap,act,untilAt]
  split <;> rfl

omit [LinearOrder I] in
lemma cancel_act (E : Finset (V × V)) (u : I → V) (i j k : I) :
    Involutive (act E u i j k) := by
  intro f
  rw [act,act_first]
  exact inverse_until _ _ _

end Frontier

end Xinghan.Plane
