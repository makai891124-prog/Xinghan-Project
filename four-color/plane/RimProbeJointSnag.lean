import RimProbeJointRead

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

variable {γ δ η : Fin 5 → Bool}

open Xinghan.Ten
variable {J : V → Stamp} {A : Time → V → Hue}

variable {U : Time → V → Bool} {t : Time}

lemma corrected.keeps (U : Time → V → Bool) (t : Time) (v : V) :
    (decode U (t+1) v = q0 ↔ corrected U t v = q0) ∧
    (decode U (t+1) v = q3 ↔ corrected U t v = q3) := by
  simp only [decode,corrected,correctedBit,add_sub_cancel_right]
  exact (by decide : ∀ i j k : Bool,
    let u := if i then !j else k
    ((k,k ^^ i) = q0 ↔ (u,u ^^ i) = q0) ∧
    ((k,k ^^ i) = q3 ↔ (u,u ^^ i) = q3)) (U t v) (U (t-1) v) (U (t+1) v)

variable [Fintype V]

theorem FullFan.four_or_near

    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (a : f ∈ holes R x) (b : g ∈ holes R x)
    (l : f ∘ ringShift p s = lockB) (r : g ∘ ringShift p s = lockB)
    (u : fixedHue x f g q0) (e : fixedHue x f g q1 ∨ fixedHue x f g q3)
    (w : ¬sameAway x f g) :
    ∃ β, f ∈ orbitRows (holes R x) p (afterJoint q) s β ∧
      (closedWord (holes R x) p (afterJoint q) β →
        16 ≤ viewMass (holes R x) p (afterJoint q) β) := by
  have t := h.joint_views z.toCriticalNet k
  obtain ⟨β,y⟩ := t.record a l
  refine ⟨β,y,fun m => ?_⟩
  have pos : 0 < viewMass (holes R x) p (afterJoint q) β := by
    rw [← t.mass s,Int.natCast_pos]
    exact Finset.card_pos.mpr ⟨_,y⟩
  have i := h.at_least_twice z k β
  have j := h.orbit_dvd z.toCriticalNet k β
  have d := h.no_three_rows z k m
  have v : viewMass (holes R x) p (afterJoint q) β ≠ 8 :=
    fun p => w (h.twin_read z k m p y b r u e)
  omega

theorem FullFan.snag_size

    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) (r : weakTen R x p U) (v : a ≠ x) (e : snag U t a) :
    ∃ β, decode U (t+1) ∈ orbitRows (holes R x) p (afterJoint q) (tickAt (t+1)) β ∧
      (closedWord (holes R x) p (afterJoint q) β →
        16 ≤ viewMass (holes R x) p (afterJoint q) β) := by
  apply h.four_or_near z k (g:=corrected U t)
    (rim_rows.mpr fun _ _ => r.proper _) (rim_rows.mpr fun _ _ => r.fixed_proper _)
    (r.rim _) (r.fixed_rim _) (fun b _ => (corrected.keeps U t b).1)
    (.inr fun b _ => (corrected.keeps U t b).2)
  exact fun d => corrected.agrees.mp (d _ v).symm e

theorem FullFan.weak_sixty

    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) (m : threeSixes R S p)
    (r : weakTen R x p U) : 5760 ≤ (holes R x).card := by
  by_contra! d
  obtain ⟨t,v,l,e⟩ := h.has_snag z r
  obtain ⟨β,u,w⟩ := h.snag_size z k r l e
  have pos : 0 < viewMass (holes R x) p (afterJoint q) β := by
    rw [← (h.joint_views z.toCriticalNet k).mass (tickAt (t+1)),Int.natCast_pos]
    exact Finset.card_pos.mpr ⟨_,u⟩
  have o := w (h.under_sixty z k d m pos)
  rw [h.small_mass z k d m pos] at o
  omega
end Frontier

end Xinghan.Plane
