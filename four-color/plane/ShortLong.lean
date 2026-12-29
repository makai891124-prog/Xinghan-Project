import BitTransport

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}

variable {u : D → Fifth} {s : D → Bool}


variable [Fintype D] {x y : Port G u}

lemma port_value (h : G.Cubic) (x : Port G u) :
    u (oppositePort h x).val = u x.val := partner_value x.property

lemma entry_closed (h : G.PlainCubic) (hu : Flow5 G u) (hs : SplitShort G u s)
    (hx : startPort (fiveStep h.cubic) x) (hl : Long5 (u x.val)) :
    swapRead G s x.val = false := by
  have ne := (closed_port h hu x).mp hx
  have hy : Long5 (u (G.edge x.val)) := by rw [hu.edge,long_neg];exact hl
  rw [←swap_edge h.plain]
  exact swap_lone h.cubic hu hs hy ne

lemma long_trace (h : G.PlainCubic) (hu : Flow5 G u) (hs : SplitShort G u s)
    {n : ℕ} (p : Steps (fiveStep h.cubic) n x y) (hl : Long5 (u y.val)) :
    Long5 (u x.val) ∧
      swapRead G s y.val =
        if n % 2 = 1 then !(swapRead G s x.val) else swapRead G s x.val := by
  induction p with
  | stay => exact ⟨hl,by simp⟩
  | @go n x y z e _ ih =>
    have ⟨hy,hp⟩ := ih hl
    rw [fiveStep] at e
    have hx : Long5 (u x.val) := by
      rw [←e,hu.edge,long_neg,port_value h.cubic x] at hy
      exact hy
    have ht : swapRead G s y.val = !(swapRead G s x.val) := by
      rw [←e,swap_edge h.plain]
      exact swap_partner h.cubic hu hs hx x.property
    refine ⟨hx,?_⟩
    rw [hp,ht]
    by_cases f : n%2 = 1
    · simp [f,show (n+1)%2 ≠ 1 by omega]
    · simp [f,show (n+1)%2 = 1 by omega]

theorem split_long (h : G.PlainCubic) (hu : Flow5 G u) (hs : SplitShort G u s) :
    LongEven h.cubic u := by
  intro x y n hx hy p hl
  have ⟨hlx,he⟩ := long_trace h hu hs p (by rw [port_value h.cubic y];exact hl)
  have hpy : swapRead G s (oppositePort h.cubic y).val = !(swapRead G s y.val) :=
    swap_partner h.cubic hu hs hl y.property
  rw [hpy,entry_closed h hu hs hx hlx,entry_closed h hu hs hy hl] at he
  by_contra ne
  rw [ite_eq_right ne] at he
  contradiction

def light (a : Quad) : Bool := decide (a = 1 ∨ a = -1)

lemma short_lit : ∀ (x : Fifth) (b : Bool) (t : Quad), x ≠ 0 → ¬Long5 x →
    light (t+shrink x b) ≠ light t := by unfold Long5;decide

theorem half_split (hp : G.Planar) (h : G.PlainCubic) (hu : Flow5 G u)
    (hs : HalfMatch G u s) : ∃ b, SplitShort G u b := by
  obtain ⟨z,hz⟩ := (modFour G _).integrate hp (cyclic_flat h (half_flow h.cubic hu hs))
  refine ⟨light ∘ z,fun x => congrArg light (hz.face x),?_⟩
  intro x e
  have he : z (G.edge x) = z x + shrink (u x) (s x) := hz.edge x
  rw [comp_apply,he,comp_apply]
  exact short_lit _ _ _ (hu.active _) e

/-- For the very same input flow, with no relabelling or alternative
    five-colouring, the two tests recognize exactly the same data. -/
theorem same_five (hp : G.Planar) (h : G.PlainCubic) (hu : Flow5 G u) :
    LongEven h.cubic u ↔ ∃ b, SplitShort G u b := by
  constructor
  · intro e
    exact half_split hp h hu (long_match h hu e)
  · rintro ⟨b,hb⟩
    exact split_long h hu hb

end Xinghan.Plane
