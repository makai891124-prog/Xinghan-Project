import RimProbeRiseJoined

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}

lemma soloPaint.mark (b : soloPaint R z x y) (c : soloPaint R t x y)
    (a : z x ≠ t x) : x ∈ edits z t ∧ y ∈ edits z t := by
  rw [edits.mem,edits.mem,←b.equal,←c.equal]
  exact ⟨a,a⟩

lemma soloPaint.force_inside (b : soloPaint R z x y) (c : soloPaint R t x y)
    (a : z x ≠ t x) (r : forceArc R z t i j) :
    i ∈ edits z t ∧ j ∈ edits z t := by
  have k := b.mark c a
  constructor
  · rw [edits.mem]
    intro d
    rcases b.all _ _ r.1 (d.trans r.2) with ⟨p,_⟩|⟨p,_⟩
    · exact (edits.mem.mp k.1) (p ▸ d)
    exact (edits.mem.mp k.2) (p ▸ d)
  rw [edits.mem]
  intro d
  rcases c.all _ _ r.1 (r.2.trans d) with ⟨_,p⟩|⟨_,p⟩
  · exact (edits.mem.mp k.2) (p ▸ d)
  exact (edits.mem.mp k.1) (p ▸ d)

end Frontier

end Xinghan.Plane
