import RimProbeRiseCensus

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

theorem gains.departure (m : CriticalNet R S) (p : closestSolo R z t x y x y)
    (a : z x ≠ t x) (c : soloPaint R l x y) (b : z x ≠ l x)
    (k : i ∈ gains z t l) :
    ∃ j w, connect (forceArc R t l) i j ∧ j ∈ gains z t l ∧
      forceArc R t l j w ∧ w ∈ edits z t ∧ w ∈ edits z l := by
  obtain ⟨f,_,q⟩ := p.reserve_other m a c b
  obtain ⟨g,h⟩ := q ⟨i,k⟩
  by_contra n
  have r {d : S} (v : connect (forceArc R t l) i d) : d ∈ gains z t l := by
    induction v with
    | refl => exact k
    | @tail j w u e ih =>
      have d : forceArc R z t w j := ⟨m.simple.back _ _ e.1,
        e.2.symm.trans (mem.mp ih).2.symm⟩
      have h := (p.fst.force_inside p.snd a d).1
      by_contra s
      have y := edits.mem.mp h
      exact n ⟨j,w,u,ih,e,h,edits.mem.mpr (fun t => s (mem.mpr ⟨y,t⟩))⟩
  exact (mem.mp g).1 (mem.mp (r h)).2

theorem gains.no_jump (p : closestSolo R z t x y x y)
    (a : z x ≠ t x) (i₀ : i ∈ gains z t l) (j₀ : j ∈ gains z l t) :
    ¬forceArc R t l i j := by
  intro s
  have h := (mem.mp i₀).2.trans (s.2.trans (mem.mp j₀).2.symm)
  have d : j ∈ edits z t := by
    have k := p.fst.mark p.snd a
    rcases p.fst.all _ _ s.1 h with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact k.2
    exact k.1
  exact (edits.mem.mp d) (mem.mp j₀).2

end Frontier

end Xinghan.Plane
