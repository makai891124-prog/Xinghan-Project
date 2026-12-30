import RimProbePortLift

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy Kempe Xinghan.Cuts
variable {w r u : Fin 5 → Hue} {a b c d e : Hue} {i j s : Fin 5}
variable {V : Type} {R : V → V → Prop} {x : V} {p : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue}

/-- A nonzero assignment to the rim edges. At corner i these two edges
    and the prescribed port have the three different nonzero differences. -/
def ringFills (u r : Fin 5 → Hue) :=
  missesAt r q0 ∧ ∀ i, portLabel r i = u i

theorem ringFills.tait (h : ringFills u r) (t : ∀ i, u i ≠ q0) (i : Fin 5) :
    FourNames q0 (r i) (r (i+1)) (u i) := by
  rw [← h.2 i]
  have d : r i ≠ r (i+1) := fun e => t i ((h.2 i).symm.trans (port_zero.mpr e))
  have p := four_offsets q0 (r i) (r (i+1)) (h.1 i).symm d (h.1 _).symm
  have s : ∀ b : Hue, Cuts.diff b q0 = b ∧ Cuts.diff q0 b = b := by decide
  rw [(s _).1,(s _).2] at p
  have b : Cuts.diff (r (i+1)) (r i) = portLabel r i :=
    (by decide : ∀ a b : Hue, Cuts.diff b a = Cuts.diff a b) _ _
  rw [b] at p
  exact ⟨p.mn,p.mv,p.mu,p.nv,p.nu,p.uv.symm⟩

theorem ringFills.iff :
    ringFills (portLabel w) r ↔ ∃ a, missesAt w a ∧ ∀ i, r i = Cuts.diff a (w i) := by
  constructor
  · rintro ⟨t,d⟩
    obtain ⟨a,h⟩ := port_equal d
    refine ⟨a,fun i e => t i ?_,h⟩
    rw [h,e]
    exact diff_zero.mpr rfl
  rintro ⟨a,p,h⟩
  refine ⟨fun i t => p i ?_,?_⟩
  · rw [h] at t
    exact (diff_zero.mp t).symm
  rw [funext h]
  exact port_translate a w

theorem ringFills.test :
    (∃ r, ringFills (portLabel w) r) ↔ ¬Surjective w := by
  rw [port_absent]
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨a,p,_⟩ := ringFills.iff.mp h
    exact ⟨a,p⟩
  rintro ⟨a,p⟩
  exact ⟨fun j => Cuts.diff a (w j),ringFills.iff.mpr ⟨a,p,fun _ => rfl⟩⟩

theorem ringFills.unique (h : goodWord w) (x : ringFills (portLabel w) u)
    (y : ringFills (portLabel w) r) : u = r := by
  obtain ⟨a,p,m⟩ := ringFills.iff.mp x
  obtain ⟨b,q,n⟩ := ringFills.iff.mp y
  have g := p.unique h q
  subst b
  exact funext fun i => (m i).trans (n i).symm
end Frontier

end Xinghan.Plane
