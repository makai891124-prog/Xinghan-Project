import Branching

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

variable {D : Type} [Fintype D] {G : Hypermap D} {z : D → Digit}


def label (x : D × Digit) : Color := code x.2

omit [Fintype D] in
theorem three_tait (a : Arrows G z) : Tait (threefold G z) label := by
  refine ⟨fun _ => rfl,fun x => code_ne _,?_⟩
  rintro ⟨x,t⟩
  change addc (code (t+z x+z (G.node x))) (code (t+z x)) = code t
  rw [a.same]
  exact code_step _ _ (a.live x)

theorem three_plain (h : G.PlainCubic) (a : Arrows G z) : (threefold G z).PlainCubic := by
  constructor
  · apply (threefold G z).plainP.mpr
    rintro ⟨x,t⟩ _
    have hp := G.plainP.mp h.plain x (Set.mem_univ x)
    exact ⟨Prod.ext hp.1 rfl,fun e => hp.2 (congrArg Prod.fst e)⟩
  · apply (threefold G z).cubicP.mpr
    rintro ⟨x,t⟩ _
    have hc := G.cubicP.mp h.cubic x (Set.mem_univ x)
    refine ⟨Prod.ext hc.1 ?_,fun e => hc.2 (congrArg Prod.fst e)⟩
    change t + z x + z (G.node x) + z (G.node (G.node x)) = t
    rw [a.same,a.same,a.same,triple_update]

/-- Face colours upstairs with their three prescribed edge differences. -/
structure Frame (G : Hypermap D) (z : D → Digit) (s : D × Digit → Color) : Prop where
  edge : ∀ x t, s (G.edge x,t) = addc (code t) (s (x,t))
  face : ∀ x t, s (G.face x,t - z (G.face x)) = s (x,t)

theorem frame_of_plane (h : G.PlainCubic) (a : Arrows G z)
    (hp : (threefold G z).Planar) : ∃ s, Frame G z s := by
  obtain ⟨s,hs⟩ := (spin (threefold G z) label).integrate hp
    (flat_spin (three_plain h a) (three_tait a))
  exact ⟨s,fun x t => hs.edge (x,t),fun x t => hs.face (x,t)⟩

variable {s : D × Digit → Color}

omit [Fintype D] in
theorem Frame.colour (hs : Frame G z s) : (threefold G z).Coloring s := by
  constructor
  · rintro ⟨x,t⟩ he
    have eq := hs.edge x t
    change s (G.edge x,t) = s (x,t) at he
    apply code_ne t
    rw [← addcK (code t) (s (x,t)),← eq,he,addcc]
  · exact fun u => hs.face u.1 u.2

theorem Frame.fixed (hs : Frame G z s) {x : D} (hx : charge G.face z x ≠ 0)
    (a b : Digit) : s (x,a) = s (x,b) :=
  (threefold G z).coloring_cface hs.colour (full_branch G.faceI z x hx a b)

/-- A touched face collapses its three sheet colours. Two collapsed ends
    of one edge would give one fixed difference equal to three distinct colours. -/
theorem Frame.adjacent (hs : Frame G z s) (x : D) (hx : charge G.face z x ≠ 0) :
    charge G.face z (G.edge x) = 0 := by
  by_contra hy
  have hh := hs.fixed hy 0 1
  rw [hs.edge,hs.edge,hs.fixed hx 0 1,addcC (code 0),addcC (code 1)] at hh
  have c : code 0 = code 1 := addcI _ hh
  contradiction

theorem two_apart (hp : G.Planar) (hc : G.Connected) (h : G.PlainCubic)
    (a : Arrows G z) (small : defects G.face z = 2) :
    ∀ x, charge G.face z x ≠ 0 → charge G.face z (G.edge x) = 0 := by
  obtain ⟨s,hs⟩ := frame_of_plane h a (plane_two hp hc h.cubic a small).2
  exact hs.adjacent

end Xinghan.Plane
