import RimProbeFoldOverlap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}

variable [Fintype V]

lemma dialRun.mark_run (d : dialRun (holes R x) p y x β B) : markRun R x B :=
  ⟨fun m _ _ e => rim_rows.mp (orbit_mem.mp (d m).1).1 e,fun m => (d m).2⟩

lemma dialRun.mark_border (d : dialRun (holes R x) p y x β B) :
    markedRim p (secondMark B) := by
  intro i
  have u (n : ℕ) : B n (p i) = q2 ↔ outer (tickSeat i) (loopTick n) := by
    have t := (orbit_mem.mp (d n).1).2.1 (i - tickAt (loopTick n))
    rw [show tickAt (loopTick n) + (i - tickAt (loopTick n)) = i by simp] at t
    rw [t,tick_lookup]
  funext s
  apply propext
  constructor
  · rintro ⟨m,rfl,k⟩
    exact (u _).mp k
  intro r
  exact ⟨s.val,loopTick.val s,(u _).mpr (by rwa [loopTick.val])⟩

theorem FullFan.second_overlap
 (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) :
    ∃ a c, omitAt R x a c ∧ ∃ n m, loopTick n = loopTick m ∧
      B n a = q2 ∧ B m c = q2 := by
  obtain ⟨a,c,k,i,⟨n,u,w⟩,⟨m,d,v⟩⟩ := h.mark_overlap z b.mark_border b.mark_run.atlas
  exact ⟨a,c,k,n,m,u.trans d.symm,w,v⟩
end Frontier

end Xinghan.Plane
