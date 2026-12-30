import RimProbeJointDisk

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {F G : V → Bool} {L : V → ℤ} {A : Fin 5 → V → Bool}

open Xinghan.Ten Kempe
variable {U : Time → V → Bool} {t : Time}

def weakTen (R : V → V → Prop) (x : V) (p : Fin 5 → V) (U : Time → V → Bool) :=
  (∀ t i, U t (p (tickAt t+i)) = (lockB i).1) ∧
  (∀ t a b, omitAt R x a b → U t a ≠ U t b ∨ U (t+1) a ≠ U (t+1) b)

def decode (U : Time → V → Bool) (t : Time) (v : V) : Hue :=
  (U t v, U t v ^^ U (t-1) v)

def snag (U : Time → V → Bool) (t : Time) (v : V) :=
  U t v = true ∧ U (t-1) v = U (t+1) v

lemma weakTen.rim (h : weakTen R x p U) (t : Time) :
    decode U t ∘ ringShift p (tickAt t) = lockB := by
  funext i
  have r : U (t-1) (p (tickAt t+i)) = (lockB (i+2)).1 := by
    have d := h.1 (t-1) (i+2)
    rwa [(by decide : ∀ (t : Time) (i : Fin 5), tickAt (t-1)+(i+2) = tickAt t+i) t i] at d
  simp only [comp_apply,ringShift,decode,h.1,r]
  clear r
  revert i
  decide

lemma weakTen.proper (h : weakTen R x p U) (t : Time) (e : omitAt R x a b) :
    decode U t a ≠ decode U t b := by
  have c := h.2 (t-1) _ _ e
  rw [sub_add_cancel] at c
  exact (by decide : ∀ i j k l : Bool, i ≠ j ∨ k ≠ l →
    (k, k ^^ i) ≠ (l, l ^^ j)) _ _ _ _ c

lemma decode.law (U : Time → V → Bool) (t : Time) (v : V) :
    (¬snag U t v) ↔ ((decode U t v = q2 ↔ decode U (t+1) v = q1) ∧
      (decode U t v = q3 ↔ decode U (t+1) v = q2)) := by
  simp only [snag,decode,add_sub_cancel_right]
  exact (by decide : ∀ i j k : Bool, ¬(i = true ∧ j = k) ↔
    (((i, i ^^ j) = q2 ↔ (k, k ^^ i) = q1) ∧
     ((i, i ^^ j) = q3 ↔ (k, k ^^ i) = q2))) _ _ _
end Frontier

end Xinghan.Plane
