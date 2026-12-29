import Mobile

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D} {b : D → Bool} {u v : D → Digit}


lemma active_iff (hu : Flux G b u) (x : D) : u x ≠ 0 ↔ free G b x := by
  rw [ne_eq,hu.silent]
  simp [free]

variable [Fintype D]

omit [Fintype D] in
lemma tribe_onto (G : Hypermap D) (b : D → Bool) : Surjective (tribe G b) := by
  intro i
  obtain ⟨p,rfl⟩ := block_surj _ i
  obtain ⟨x,rfl⟩ := block_surj _ p
  exact ⟨x,rfl⟩

lemma tribe_at_node (G : Hypermap D) (b : D → Bool) (x : D) :
    tribe G b (G.node x) = tribe G b x := by rw [tribe,tribe,same_site]

theorem tribe_grouped (h : G.Plain) (hu : Flux G b u) :
    Grouped G u (tribe G b) := by
  refine ⟨?_,fun x _ _ => tribe_at_node G b x⟩
  intro x hx
  let e : Mobile G b := ⟨side G x,(mobile_iff h _ _).mpr ((active_iff hu x).mp hx)⟩
  have ei : tribe G b (flagAt G (side G x)) = tribe G b (G.edge (flagAt G (side G x))) :=
    end_block (tailSite G b) (headSite G b) e
  rcases two_flags h (side_flag G (side G x)).symm with he|he
  · rw [he] at ei
    exact ei.symm
  · rw [he,G.plain_eq h] at ei
    exact ei

lemma read_scaled (G : Hypermap D) (b : D → Bool) (u : D → Digit)
    (s : Tribe G b → Digit) (x : D) :
    reading G b (scale u (tribe G b) s) x = reading G b u x * s (tribe G b x) := by
  unfold reading scale
  simp only [tribe_at_node]
  split
  · rfl
  · rw [add_mul]

/-- Silent darts carry no extra parameters. Every forest component
    controls a nonzero sign at each of its vertices. -/
theorem scale_faithful (hc : G.Cubic) (hb : Pins G b) (hu : Flux G b u) :
    Injective (scale u (tribe G b)) := by
  intro s t he
  funext i
  obtain ⟨x,rfl⟩ := tribe_onto G b i
  have e := congrArg (fun w => reading G b w x) he
  rw [read_scaled,read_scaled] at e
  exact (sign_inverse _ _ (hu.live hb hc x)).symm.trans
    ((congrArg (fun a => reading G b u x * a) e).trans (sign_inverse _ _ (hu.live hb hc x)))

omit [Fintype D] in
lemma read_ratio (hu : Flux G b u) (hv : Flux G b v) {x : D} (hx : u x ≠ 0) :
    reading G b u x * reading G b v x = u x * v x := by
  have ha := ((active_iff hu x).mp hx).1
  unfold reading
  simp only [ha,Bool.false_eq_true,↓reduceIte]
  by_cases hy : u (G.node x) = 0
  · rw [hy,(hu.support hv _).mp hy,add_zero,add_zero]
  · rw [hu.meet _ hx hy,hv.meet _ (mt (hu.support hv _).mpr hx) (mt (hu.support hv _).mpr hy)]
    exact (show ∀ a b : Digit, (a+a)*(b+b) = a*b by decide) _ _

theorem scale_complete (hc : G.Cubic) (hb : Pins G b) (hu : Flux G b u) (hv : Flux G b v) :
    ∃ s : Tribe G b → Digit, Live s ∧ scale u (tribe G b) s = v := by
  let w := fun x => reading G b u x * reading G b v x
  obtain ⟨f,hf⟩ := on_sites (G := G) (k := w)
    (fun x => by rw [show w (G.node x) = _ * _ from rfl,hu.turns hb hc,hv.turns hb hc])
  have eq (e : Mobile G b) : f (tailSite G b e) = f (headSite G b e) := by
    let x := flagAt G e.val
    change f (site G x) = f (site G (G.edge x))
    rw [hf,hf]
    have hx := (active_iff hu x).mpr e.property
    have hy : u (G.edge x) ≠ 0 := by rw [hu.reverse];exact neg_ne_zero.mpr hx
    unfold w
    rw [read_ratio hu hv hx,read_ratio hu hv hy,hu.reverse,hv.reverse,neg_mul_neg]
  obtain ⟨s,hs⟩ := constant_ends eq
  have at_x (x : D) : s (tribe G b x) = w x := (hs (site G x)).trans (hf x)
  refine ⟨s,?_,?_⟩
  · intro i
    obtain ⟨x,rfl⟩ := tribe_onto G b i
    rw [at_x]
    exact units _ _ (hu.live hb hc x) (hv.live hb hc x)
  · funext x
    rw [scale,at_x]
    by_cases hx : u x = 0
    · rw [hx,(hu.support hv _).mp hx,zero_mul]
    · unfold w
      rw [read_ratio hu hv hx,sign_inverse _ _ hx]

/-- An exact parametrization, including in the empty network. -/
def componentChoices (h : G.PlainCubic) (hb : Pins G b) (hu : Flux G b u) :
    {s : Tribe G b → Digit // Live s} ≃ {v // Flux G b v} := by
  let run := fun s : {s : Tribe G b → Digit // Live s} =>
    (⟨scale u (tribe G b) s.val,vary_flux hu (tribe_grouped h.plain hu) s.property⟩ :
      {v // Flux G b v})
  refine Equiv.ofBijective run ⟨fun s t e =>
    Subtype.ext (scale_faithful h.cubic hb hu (congrArg Subtype.val e)),?_⟩
  rintro ⟨v,hv⟩
  obtain ⟨s,hs,e⟩ := scale_complete h.cubic hb hu hv
  exact ⟨⟨s,hs⟩,Subtype.ext e⟩

end Xinghan.Plane
