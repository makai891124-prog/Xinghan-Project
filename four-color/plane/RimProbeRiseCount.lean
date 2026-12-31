import RimProbeRiseGate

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

theorem closestSolo.exact_region (m : CriticalNet R S) (p : closestSolo R z t x y x y)
    (a : z x ≠ t x) : i ∈ edits z t ↔ connect (forceArc R z t) x i := by
  refine ⟨p.cover m (.inl rfl),?_⟩
  intro h
  induction h with
  | refl => exact (p.fst.mark p.snd a).1
  | tail _ h _ => exact (p.fst.force_inside p.snd a h).2

theorem closestSolo.strong (m : CriticalNet R S) (p : closestSolo R z t x y x y)
    (a : i ∈ edits z t) (b : j ∈ edits z t) :
    connect (forceArc R z t) i j :=
  connect_trans (p.through m (.inl rfl) (.inl rfl) a).2 (p.cover m (.inl rfl) b)

theorem closestSolo.no_arcs_out (p : closestSolo R z t x y x y)
    (a : z x ≠ t x) (h : i ∉ edits z t) :
    ¬forceArc R z t i j ∧ ¬forceArc R z t j i :=
  ⟨fun r => h (p.fst.force_inside p.snd a r).1,fun r => h (p.fst.force_inside p.snd a r).2⟩

end Frontier

end Xinghan.Plane
