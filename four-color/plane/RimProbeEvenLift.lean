import RimProbeEvenOdd

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Fin.CommRing Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {r w : S → Bool} {e : S × S} {i j : D}

theorem FlatPrint.test (p : FlatPrint R S G k) (g : D → Bit) (v : Pairing.Probe G (p.mask r) g)
    (a : ∀ i, cardBit (w (p.tag i)) = g i) :
    w ∈ fixedRows (arcPorts R S) r := by
  rw [fixedRows.mem,Finset.eq_empty_iff_forall_notMem]
  intro e h
  obtain ⟨k,o,s⟩ := interiorCut.mem.mp h
  obtain ⟨i,l,u⟩ := p.link (a:=e.1) (b:=e.2) (arcPorts.mem.mp k).1
  have b := v.gate i (p.hit.mpr (by rw [l,u];exact o))
  rw [←a,←a,l,u] at b
  have d : Injective cardBit := by unfold Injective;decide
  exact s (d b.symm)

theorem FlatPrint.quiet (p : FlatPrint R S G k) (h : allEven (arcPorts R S) r) :
    Pairing.Quiet G (p.mask r) (fun _ => 1) := by
  intro g v
  obtain ⟨w,a⟩ := p.down g v.face
  have o := (p.parity w).mpr (h w (p.test g v a))
  simpa only [a,one_mul] using o

end Frontier

end Xinghan.Plane
