import RimProbeJointDecode

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {F G : V → Bool} {L : V → ℤ} {A : Fin 5 → V → Bool}

open Xinghan.Ten Kempe
variable {U : Time → V → Bool} {t : Time}

theorem DiskSum.no_ten_loop (d : DiskSum R x p) {C : Time → V → Hue}
    (a : ∀ t a b, omitAt R x a b → C t a ≠ C t b)
    (b : ∀ t, C t ∘ ringShift p (tickAt t) = lockB)
    (c : ∀ t, pulse (C t) (C (t+1)) x) : False := by
  let J := tickSet C
  have m : ∀ v, v ≠ x → Sparse (J v) := fun _ r => ticks_are_spaced c r
  have n : ∀ a b, omitAt R x a b → Pair (J a) (J b) :=
    fun _ _ r => tight_pair c r.1 r.2.1 (fun t => a t _ _ r)
  have o (i : Fin 5) : J (p i) = outer (tickSeat i) := by
    funext t
    have r : C t (p i) = lockB (i - tickAt t) := by
      simpa only [comp_apply,ringShift,show tickAt t+(i-tickAt t)=i by simp]
        using congrFun (b t) (i-tickAt t)
    apply propext
    rw [show J = tickSet C by rfl,tickSet,r,tick_lookup]
  let W := fun u v => winding (J u) (J v)
  have f : ∀ u v w, omitAt R x u v → omitAt R x v w → omitAt R x w u →
      faceLine W u v w = 0 :=
    fun _ _ _ i j k => face_zero ⟨m _ i.1,m _ j.1,m _ k.1,n _ _ i,n _ _ j,n _ _ k⟩
  have z := d.flow W (fun _ _ => integer_lift.skew _ _) f
  have w (i : Fin 5) : W (p i) (p (i+1)) = -2 := by
    unfold W
    rw [o,o,winding_reverse]
    exact congrArg Neg.neg (by simpa only [tickSeat_prev] using integer_lift.rim (tickSeat (i+1)))
  simp only [w] at z
  revert z
  decide

theorem DiskSum.has_snag (d : DiskSum R x p) (h : weakTen R x p U) :
    ∃ t v, v ≠ x ∧ snag U t v := by
  by_contra k
  exact d.no_ten_loop (C:=decode U) (fun t _ _ => h.proper t) h.rim
    (fun t v l => (decode.law _ _ _).mp fun a => k ⟨t,v,l,a⟩)

theorem FullFan.has_snag [Fintype V] (h : FullFan R x p) (z : MaximalNet R S)
    (g : weakTen R x p U) : ∃ t v, v ≠ x ∧ snag U t v := by
  by_contra k
  exact h.no_ten_loop z (A:=decode U) (fun t => rim_rows.mpr fun _ _ e => g.proper t e)
    g.rim (fun t v l => (decode.law _ _ _).mp fun a => k ⟨t,v,l,a⟩)
end Frontier

end Xinghan.Plane
