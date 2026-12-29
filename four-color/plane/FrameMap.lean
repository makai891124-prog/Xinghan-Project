import Bills

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D} {b : D → Bool} {u v : D → Digit}


/-- All marked observations, including multiple representatives on a
    marked face. Duplicate rows do not affect the quiet subspace. -/
def tableAt (G : Hypermap D) (b : D → Bool) (u : D → Digit) :
    {x // b x = true} → Tribe G b → Digit :=
  fun i => matrix G u (tribe G b) i.val

variable [Fintype D]

theorem quiet_iff (G : Hypermap D) (b : D → Bool) (u : D → Digit)
    (s : Tribe G b → Digit) :
    Quiet (tableAt G b u) s ↔ Balanced G b (scale u (tribe G b) s) := by
  constructor
  · intro h x hx
    rw [read_matrix]
    exact h ⟨x,hx⟩
  · rintro h ⟨x,hx⟩
    exact (read_matrix _ _ _ _ x).symm.trans (h x hx)

theorem quiet_solution (h : G.PlainCubic) (hb : Pins G b) (hu : Flux G b u) :
    (∃ s, Quiet (tableAt G b u) s ∧ Live s) ↔ ∃ v, Flux G b v ∧ Balanced G b v := by
  constructor
  · rintro ⟨s,hq,hs⟩
    exact ⟨_,vary_flux hu (tribe_grouped h.plain hu) hs,(quiet_iff G b u s).mp hq⟩
  · rintro ⟨v,hv,hq⟩
    obtain ⟨s,hs,rfl⟩ := scale_complete h.cubic hb hu hv
    exact ⟨s,(quiet_iff G b u s).mpr hq,hs⟩

variable {p q r : Tribe G b → Digit}

theorem frame_colour (hp : G.Planar) (h : G.PlainCubic) (hb : Pins G b) (hu : Flux G b u)
    (h1 : Quiet (tableAt G b u) p) (h2 : Quiet (tableAt G b u) q)
    (h3 : Quiet (tableAt G b u) r) (hs : SignedFrame p q r)
    (hx : ¬ AllSix p q r ∨ ¬ Injective (bills (tableAt G b u) p q r)) :
    G.FourColorable := by
  have hv : ∃ s, Quiet (tableAt G b u) s ∧ Live s := by
    by_contra no
    exact hx.elim (fun hn => no (blend_solves h1 h2 h3 hs hn))
      (fun hn => hn (distinct_bills h1 h2 h3 hs no))
  obtain ⟨v,ht,hv⟩ := (quiet_solution h hb hu).mp hv
  exact colour_pins hp h hb ht hv

/-- A map without a four-colouring would have to pass both tests for every
    signed frame at every placement. The existence of a frame which
    fails one of the tests is not assumed in this implication. -/
theorem frame_barrier (hp : G.Planar) (h : G.PlainCubic) (no : ¬ G.FourColorable)
    (hb : Pins G b) (hu : Flux G b u) (h1 : Quiet (tableAt G b u) p)
    (h2 : Quiet (tableAt G b u) q) (h3 : Quiet (tableAt G b u) r) (hs : SignedFrame p q r) :
    AllSix p q r ∧ Injective (bills (tableAt G b u) p q r) := by
  constructor
  · by_contra hn
    exact no (frame_colour hp h hb hu h1 h2 h3 hs (Or.inl hn))
  · by_contra hn
    exact no (frame_colour hp h hb hu h1 h2 h3 hs (Or.inr hn))

end Xinghan.Plane
