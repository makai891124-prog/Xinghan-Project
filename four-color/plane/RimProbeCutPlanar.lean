import RimProbeArmExact

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

def shadeCount (E : Finset (V × V)) (x : V → Bool) :=
  (E.filter (fun a => x a.1 ≠ x a.2)).card

def shadeGap (E : Finset (V × V)) (x : V → Bool) :=
  (E.filter (fun a => x a.1 = x a.2)).card

lemma shadeCount.both (E : Finset (V × V)) (x : V → Bool) :
    shadeCount E x + shadeGap E x = E.card := by
  simpa only [shadeCount,shadeGap,ne_eq,add_comm] using
    (Finset.card_filter_add_card_filter_not (s:=E) (fun a => x a.1 = x a.2))

def cutBound (E : Finset (V × V)) (t : ℕ) :=
  ∀ x, shadeCount E x ≤ 2*t

def maximalBits (E : Finset (V × V)) (t : ℕ) (x : V → Bool) :=
  shadeCount E x = 2*t

theorem arcPorts.shade_limit (g : Neighbours R) (h : Drawn R) (u : CoversNames R S)
    (k : 3 ≤ S.card) (x : S → Bool) :
    shadeCount (arcPorts R S) x + 4 ≤ 2 * S.card := by
  let y := fun v => if a : v ∈ S then x ⟨v,a⟩ else false
  have pr : arcPorts (crossOnly R y) S =
      (arcPorts R S).filter (fun i => x i.1 ≠ x i.2) := by
    ext ⟨⟨v,hv⟩,⟨w,hw⟩⟩
    simp only [arcPorts.mem,crossOnly,y,Finset.mem_filter,dite_eq_left hv,dite_eq_left hw]
    tauto
  have l := cross_simple g y
  have a := no_three_planar l (fewer_edges h (fun _ _ t => t.1))
    (S:=S) (fun _ _ t => u _ _ t.1) k (cross_no_three R y)
  have e := arcPorts.size l S
  rw [pr] at e
  unfold shadeCount
  omega

theorem arcPorts.bounded (g : Neighbours R) (h : Drawn R) (u : CoversNames R S)
    (k : 3 ≤ S.card) :
    cutBound (arcPorts R S) (S.card - 2) := by
  intro x
  have := arcPorts.shade_limit g h u k x
  omega
end Frontier

end Xinghan.Plane
