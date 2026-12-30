import RimProbeJointSpread

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {F G : V → Bool} {L : V → ℤ} {A : Fin 5 → V → Bool}

open Xinghan.Ten Kempe
variable {U : Time → V → Bool} {t : Time}

lemma corrected.agrees : corrected U t a = decode U (t+1) a ↔ ¬snag U t a := by
  constructor
  · exact fun h r => correctedBit.changed.mpr r (congrArg Prod.fst h)
  intro r
  have d : correctedBit U t a = U (t+1) a :=
    by_contra fun k => r (correctedBit.changed.mp k)
  simp only [corrected,d,decode,add_sub_cancel_right]

lemma weakTen.fixed_rim (h : weakTen R x p U) (t : Time) :
    corrected U t ∘ ringShift p (tickAt (t+1)) = lockB := by
  funext i
  exact (corrected.agrees.mpr (h.outside t (tickAt (t+1)+i))).trans
    (congrFun (h.rim (t+1)) i)

lemma weakTen.fixed_proper (h : weakTen R x p U) (t : Time) (e : omitAt R x a b) :
    corrected U t a ≠ corrected U t b := by
  intro r
  have l : correctedBit U t a = correctedBit U t b := congrArg Prod.fst r
  have f := congrArg Prod.snd r
  change (correctedBit U t a ^^ U t a) = (correctedBit U t b ^^ U t b) at f
  rw [l] at f
  have g := (by decide : ∀ i j k : Bool, (i ^^ j) = (i ^^ k) → j = k) _ _ _ f
  unfold correctedBit at l
  rw [g] at l
  cases y : U t b with
  | false =>
    exact (h.2 t _ _ e).elim (fun n => n g) (fun n => n (by simpa [y] using l))
  | true =>
    have s := h.2 (t-1) _ _ e
    rw [sub_add_cancel] at s
    exact (s.resolve_right (fun n => n g)) (by simpa [y] using l)

theorem DiskSum.local_choice (d : DiskSum R x p) (h : weakTen R x p U) :
    ∃ (t : Time) (u v : V → Hue), (∀ a b, omitAt R x a b → u a ≠ u b) ∧
      (∀ a b, omitAt R x a b → v a ≠ v b) ∧ u ∘ ringShift p (tickAt (t+1)) = lockB ∧
      v ∘ ringShift p (tickAt (t+1)) = lockB ∧ pulse (decode U t) v x ∧
      (∃ r, r ≠ x ∧ u r ≠ v r) ∧ (∀ a, u a = v a ↔ ¬snag U t a) := by
  obtain ⟨t,r,q,s⟩ := d.has_snag h
  exact ⟨t,decode U (t+1),corrected U t,fun _ _ => h.proper _,fun _ _ => h.fixed_proper _,
    h.rim _,h.fixed_rim _,corrected.pulse _ _ _,⟨r,q,fun e => corrected.agrees.mp e.symm s⟩,
    fun _ => eq_comm.trans corrected.agrees⟩
end Frontier

end Xinghan.Plane
