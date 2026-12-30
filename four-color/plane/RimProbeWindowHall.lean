import RimProbeWindowFloor

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

variable {a d m : I} {L : I → Prop} {p : I → Bool}

def windowPeer (b : Bool) (a d : I) (f g : I → Hue) : Prop :=
  ∃ U, InnerWindow (lane b ∘ f) a d U ∧ untilAt b (· ∈ U) f = g

omit [LinearOrder I] in
lemma keeper (b : Bool) (U : Finset I) (w : I → Hue) :
    lane b ∘ untilAt b (· ∈ U) w = lane b ∘ w := by
  funext i
  simp only [comp_apply,untilAt]
  split <;> simp [lane_invert]

variable {v : I → Hue}

lemma peer_reverse (e : windowPeer b a d w v) : windowPeer b a d v w := by
  obtain ⟨U,m,rfl⟩ := e
  refine ⟨U,?_,inverse_until _ _ _⟩
  rwa [keeper]

lemma peer_changes (e : windowPeer b a d w v) : w ≠ v := by
  obtain ⟨U,m,rfl⟩ := e
  obtain ⟨i,h⟩ := m.some
  intro k
  have y := congrFun k i
  rw [untilAt,ite_eq_left h] at y
  have z : ∀ (b : Bool) (x : Hue), x ≠ invert b x := by decide
  exact z _ _ y

variable [Fintype I] [Fintype V]

/-- Compare any collection of boundary words with a collection containing
    all of its possible partners. Overlaps in the right side are counted once. -/
theorem window_hall (z : diskOrderOn E u) (m : Flexible E T) (b : Bool)
    (lo : ∀ w, a ≤ w) (hi : ∀ w, w ≤ d) (F G : (I → Hue) → Prop)
    (t : ∀ v, F v → twoTurns (lane b ∘ v))
    (cover : ∀ v w, F v → windowPeer b a d v w → G w) :
    (T.filter (fun f => F (f ∘ u))).card ≤ (T.filter (fun f => G (f ∘ u))).card := by
  let gain := fun v : I → Hue => (if G v then (1:ℤ) else 0) - (if F v then 1 else 0)
  have k : 0 ≤ ∑ f ∈ T, gain (f ∘ u) := by
    apply window_floor z m b lo hi
    · intro f _ p
      apply t
      unfold gain at p
      split at p <;> split at p <;> first | assumption | omega
    intro f _ U q
    have e : windowPeer b a d (f ∘ u) (untilAt b (· ∈ U) (f ∘ u)) := ⟨U,q,rfl⟩
    have v := fun x => cover _ _ x e
    have w := fun x => cover _ _ x (peer_reverse e)
    unfold gain
    split <;> split <;> split <;> split <;> first | omega | tauto
  unfold gain at k
  rw [Finset.sum_sub_distrib,Finset.sum_boole,Finset.sum_boole] at k
  exact Int.ofNat_le.mp (sub_nonneg.mp k)

end Frontier

end Xinghan.Plane
