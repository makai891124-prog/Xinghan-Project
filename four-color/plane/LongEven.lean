import HalfMatch

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}

variable {u : D → Fifth} {s : D → Bool}


variable [Fintype D]

def LongEven (h : G.Cubic) (u : D → Fifth) : Prop :=
  ∀ (x y : Port G u) (n : ℕ), startPort (fiveStep h) x → startPort (fiveStep h) y →
    Steps (fiveStep h) n x (oppositePort h y) → Long5 (u y.val) → n % 2 = 1

def rhythmPick (h : G.Cubic) (x : Port G u) : Bool :=
  laneGate (oppositePort h) (fiveStep h) clock5 x ^^ clock5 x

lemma forced_start (h : G.Cubic) (hu : Flow5 G u) (he : LongEven h u) (y : Port G u)
    (hs : startPort (fiveStep h) y) (hy : Long5 (u y.val)) : rhythmPick h y = false := by
  let P : Port G u → Port G u := oppositePort h
  let S : Port G u → Port G u → Prop := fiveStep h
  let x := reference P S y
  have hr := reference_mem P S y
  have hx : startPort S x := hr.2 ⟨y,lane_mem _ _ _,hs⟩
  change (laneGate P S clock5 y ^^ clock5 y) = false
  rw [laneGate]
  by_cases p : onLane S y (reference P S y)
  · have eq := start_eq hx (start_forward hs p)
    rw [ite_eq_left p,← (show y = reference P S y from eq),Bool.xor_self]
  · have q := start_forward hx (show onLane S (P y) x from Or.resolve_left hr.1 p).symm
    obtain ⟨n,t⟩ := paths_count q
    have rh := five_rhythm h hu
    have e := parity_reading rh t
    change clock5 (oppositePort h y) = _ at e
    rw [rh.stay,ite_eq_left (he x y n hx hs t hy)] at e
    rw [ite_eq_right p,← (show clock5 y = !(clock5 (reference P S y)) from e),Bool.xor_self]

lemma rhythm_pair (h : G.PlainCubic) (hu : Flow5 G u) (x : Port G u) :
    rhythmPick h.cubic (oppositePort h.cubic x) = !(rhythmPick h.cubic x) := by
  rw [rhythmPick,rhythmPick,gate_turn (five_lanes h hu),(five_rhythm h.cubic hu).stay]
  exact (show ∀ a b : Bool, ((!a) ^^ b) = !(a ^^ b) by decide) _ _

lemma rhythm_pass (h : G.PlainCubic) (hu : Flow5 G u) {x y : Port G u}
    (hy : fiveStep h.cubic x y) : rhythmPick h.cubic y = !(rhythmPick h.cubic x) := by
  rw [rhythmPick,rhythmPick,
    gate_same (five_lanes h hu) clock5 (a:=x) (b:=y) (Or.inl (connect_of_rel hy)),
    (five_rhythm h.cubic hu).alternate hy]
  exact (show ∀ a b : Bool, (a ^^ (!b)) = !(a ^^ b) by decide) _ _

theorem long_match (h : G.PlainCubic) (hu : Flow5 G u) (he : LongEven h.cubic u) :
    HalfMatch G u (keepPort (rhythmPick (u := u) h.cubic)) := by
  let g : Port G u → Bool := rhythmPick h.cubic
  have duet : Duet G u (keepPort g) := by
    refine ⟨keep_only g,fun x hx => ?_⟩
    let p : Port G u := ⟨x,hx⟩
    change keepPort g (oppositePort h.cubic p).val = !(keepPort g p.val)
    rw [keep_yes,keep_yes]
    exact rhythm_pair h hu p
  have across (x : D) (hl : Long5 (u x)) (hx : keepPort g x = true) :
      keepPort g (G.edge x) = true := by
    let p : Port G u := ⟨x,duet.1 x hx⟩
    have hv : g p = true := (keep_yes _ p).symm.trans hx
    have hy : repeated G u (G.edge x) := by
      by_contra ne
      have hh := forced_start h.cubic hu he p ((closed_port h hu p).mpr ne) hl
      exact Bool.noConfusion (hv.symm.trans hh)
    let q : Port G u := ⟨_,hy⟩
    have hs : fiveStep h.cubic (oppositePort h.cubic p) q := by
      rw [fiveStep,port_turn _ hu]
    have hw := rhythm_pass h hu hs
    rw [rhythm_pair h hu,Bool.not_not] at hw
    exact (keep_yes g q).trans (hw.trans hv)
  refine ⟨duet,fun x hl => ?_⟩
  change keepPort g _ = keepPort g _
  by_cases hx : keepPort g x = true
  · exact (across x hl hx).trans hx.symm
  · have ne : keepPort g (G.edge x) ≠ true := by
      intro hh
      have hl' : Long5 (u (G.edge x)) := by rw [hu.edge,long_neg];exact hl
      have e := across _ hl' hh
      rw [G.plain_eq h.plain] at e
      exact hx e
    rw [Bool.eq_false_iff.mpr hx,Bool.eq_false_iff.mpr ne]

/-- Only the long lanes have to have even length. All short paths
    and all short circuits are left unconstrained. -/
theorem long_colour (hp : G.Planar) (h : G.PlainCubic) (hu : Flow5 G u)
    (he : LongEven h.cubic u) : G.FourColorable :=
  half_colour hp h hu (long_match h hu he)

end Xinghan.Plane
