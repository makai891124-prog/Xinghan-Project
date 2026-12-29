import Rotation

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

variable {D : Type} {G : Hypermap D} {b : D → Bool} {u : D → Digit}


/-- Mark any independent set of faces. The marks need not dominate. -/
structure Pins (G : Hypermap D) (b : D → Bool) : Prop where
  face : ∀ x, b (G.face x) = b x
  apart : ∀ x, b x = true → b (G.edge x) = false

/-- Arrows on edges not incident to a mark. At an untouched node all three
    incidences must point in, or all must point out. -/
structure Flux (G : Hypermap D) (b : D → Bool) (u : D → Digit) : Prop where
  reverse : ∀ x, u (G.edge x) = -u x
  silent : ∀ x, u x = 0 ↔ b x = true ∨ b (G.edge x) = true
  meet : ∀ x, u x ≠ 0 → u (G.node x) ≠ 0 → u (G.node x) = u x

def reading (G : Hypermap D) (b : D → Bool) (u : D → Digit) (x : D) : Digit :=
  if b x then u (G.node (G.node x)) else u x + u (G.node x)

def balanceAt (G : Hypermap D) (u : D → Digit) (x : D) : Digit :=
  charge G.face (fun y => u (G.node (G.node y))) x

def Balanced (G : Hypermap D) (b : D → Bool) (u : D → Digit) : Prop :=
  ∀ x, b x = true → balanceAt G u x = 0

lemma two_nonzero : ∀ a : Digit, a ≠ 0 → a+a ≠ 0 := by decide

variable [Fintype D]

lemma Pins.back (hb : Pins G b) (x : D) : b (G.edge (G.node x)) = b x := by
  rw [← hb.face (G.edge (G.node x)),G.nodeK]

lemma Pins.third (hb : Pins G b) (h : G.Cubic) (x : D) :
    b (G.edge x) = b (G.node (G.node x)) := by
  have ht := hb.back (G.node (G.node x))
  rwa [G.cubic_eq h] at ht

lemma Flux.live (hu : Flux G b u) (hb : Pins G b) (h : G.Cubic) (x : D) :
    reading G b u x ≠ 0 := by
  unfold reading
  split
  next hx =>
    have hy := hb.apart x hx
    rw [hb.third h] at hy
    have hw : b (G.node x) = false := by
      cases he : b (G.node x)
      · rfl
      · have := hb.apart _ he
        rw [hb.back,hx] at this
        contradiction
    rw [ne_eq,hu.silent,hy,hb.back,hw]
    simp
  next hx =>
    by_cases h0 : u x = 0
    · have hv := (hu.silent x).mp h0
      have hy := hv.resolve_left hx
      rw [hb.third h] at hy
      have hw := hb.apart _ hy
      rw [hb.back] at hw
      rw [h0,zero_add,ne_eq,hu.silent,hb.back,hw]
      simp [hx]
    · by_cases hy : u (G.node x) = 0
      · rwa [hy,add_zero]
      · rw [hu.meet x h0 hy]
        exact two_nonzero _ h0

lemma Flux.turns (hu : Flux G b u) (hb : Pins G b) (h : G.Cubic) (x : D) :
    reading G b u (G.node x) = reading G b u x := by
  unfold reading
  rw [G.cubic_eq h]
  by_cases hx : b x = true
  · have hn := (hu.silent (G.node x)).mpr (Or.inr ((hb.back x).trans hx))
    have he : ¬ b (G.node x) = true := by
      intro hy
      have := hb.apart _ hy
      rw [hb.back,hx] at this
      contradiction
    rw [ite_eq_right he,ite_eq_left hx,hn,zero_add]
  · rw [ite_eq_right hx]
    by_cases hy : b (G.node x) = true
    · rw [ite_eq_left hy,(hu.silent (G.node x)).mpr (Or.inl hy),add_zero]
    · rw [ite_eq_right hy]
      by_cases hz : b (G.node (G.node x)) = true
      · have h0 := (hu.silent x).mpr (Or.inr ((hb.third h x).trans hz))
        rw [h0,(hu.silent _).mpr (Or.inl hz),add_zero,zero_add]
      · have h1 : u x ≠ 0 := fun e => hz ((hb.third h x).symm.trans
          (((hu.silent x).mp e).resolve_left hx))
        have h2 : u (G.node x) ≠ 0 := fun e => hx ((hb.back x).symm.trans
          (((hu.silent _).mp e).resolve_left hy))
        have h3 : u (G.node (G.node x)) ≠ 0 := fun e => hy ((hb.back _).symm.trans
          (((hu.silent _).mp e).resolve_left hz))
        rw [hu.meet _ h2 h3,hu.meet _ h1 h2]

theorem Flux.arrows (hu : Flux G b u) (hb : Pins G b) (h : G.Cubic) :
    Arrows G (reading G b u) := ⟨hu.live hb h,hu.turns hb h⟩

end Xinghan.Plane
