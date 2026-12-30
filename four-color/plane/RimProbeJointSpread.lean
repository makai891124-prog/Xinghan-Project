import RimProbeJointBan

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {F G : V → Bool} {L : V → ℤ} {A : Fin 5 → V → Bool}

open Xinghan.Ten Kempe
variable {U : Time → V → Bool} {t : Time}

lemma weakTen.outside (h : weakTen R x p U) (t : Time) (i : Fin 5) :
    ¬snag U t (p i) := by
  have d (s : Time) : U s (p i) = (lockB (i - tickAt s)).1 := by
    simpa only [show tickAt s+(i-tickAt s)=i by simp] using h.1 s (i-tickAt s)
  simp only [snag,d]
  exact (by decide : ∀ (t : Time) (i : Fin 5), ¬((lockB (i - tickAt t)).1 = true ∧
    (lockB (i - tickAt (t-1))).1 = (lockB (i - tickAt (t+1))).1)) t i

lemma weakTen.spread (h : weakTen R x p U) (e : omitAt R x a b)
    (k : U t a = U t b) : snag U t a ↔ snag U t b := by
  have r := h.2 (t-1) _ _ e
  rw [sub_add_cancel] at r
  have v := r.resolve_right (fun l => l k)
  have w := (h.2 t _ _ e).resolve_left (fun l => l k)
  exact (by decide : ∀ i j k l m n : Bool, i = j → k ≠ l → m ≠ n →
    (i = true ∧ k = m ↔ j = true ∧ l = n)) _ _ _ _ _ _ k v w

def correctedBit (U : Time → V → Bool) (t : Time) (v : V) :=
  if U t v then !(U (t-1) v) else U (t+1) v

lemma correctedBit.changed : correctedBit U t a ≠ U (t+1) a ↔ snag U t a :=
  (by decide : ∀ i j k : Bool, ((if i then !j else k) ≠ k ↔ i = true ∧ j = k))
    (U t a) (U (t-1) a) (U (t+1) a)

def corrected (U : Time → V → Bool) (t : Time) (v : V) : Hue :=
  (correctedBit U t v, correctedBit U t v ^^ U t v)

lemma corrected.pulse (U : Time → V → Bool) (x : V) (t : Time) :
    Frontier.pulse (decode U t) (corrected U t) x := by
  intro a _
  exact (by decide : ∀ i j k : Bool,
    let u := if i then !j else k
    ((i,i ^^ j) = q2 ↔ (u,u ^^ i) = q1) ∧
    ((i,i ^^ j) = q3 ↔ (u,u ^^ i) = q2)) (U t a) (U (t-1) a) (U (t+1) a)
end Frontier

end Xinghan.Plane
