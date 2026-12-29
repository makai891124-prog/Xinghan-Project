import Street

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}


/-- A positive reward on every strict ascent, a penalty of three units on
    every descent. Face turns do not contribute. -/
def tilt (x y : Fifth) : ℤ := if x.val < y.val then 1 else -3

def minty (G : Hypermap D) (c : D → Fifth) :=
  Street G (fun _ => True) (fun x => tilt (c x) (c (G.edge x)))

def Increasing (G : Hypermap D) (c : D → Fifth) (p : D → ℤ) : Prop :=
  (∀ x, p (G.face x) = p x) ∧
    ∀ x, (c x).val < (c (G.edge x)).val →
      1 ≤ p (G.edge x) - p x ∧ p (G.edge x) - p x ≤ 3

variable {c : D → Fifth} {p : D → ℤ}

lemma increasing_iff [Finite D] (h : G.Plain) (hc : Five G c) :
    Increasing G c p ↔ Permits (minty G c) p := by
  rw [minty,street_bound]
  constructor
  · rintro ⟨hf,hi⟩
    refine ⟨hf,fun x _ => ?_⟩
    have he : (c (G.edge x)).val ≠ (c x).val := fun e => hc.apart x (Fin.ext e)
    unfold tilt
    split
    next h1 => have e := hi x h1; omega
    next h1 =>
      have t := hi (G.edge x)
      rw [G.plain_eq h] at t
      have e := t (by omega)
      omega
  · rintro ⟨hf,hi⟩
    refine ⟨hf,fun x hx => ?_⟩
    have a := hi x trivial
    have b := hi (G.edge x) trivial
    rw [G.plain_eq h] at b
    rw [tilt,ite_eq_left hx] at a
    rw [tilt,ite_eq_right (not_lt_of_ge hx.le)] at b
    omega

theorem minty_iff [Finite D] (h : G.Plain) (hc : Five G c) :
    Nonpositive (minty G c) ↔ ∃ p, Increasing G c p := by
  rw [minty,street_paths h (fun _ _ => trivial)]
  apply exists_congr
  intro p
  exact street_bound.symm.trans (increasing_iff h hc).symm

theorem minty_colour [Finite D] (h : G.Plain) (hc : Five G c)
    (hgood : Nonpositive (minty G c)) : G.FourColorable := by
  obtain ⟨p,hf,hi⟩ := (minty_iff h hc).mp hgood
  have past (x : D) (h1 : (c x).val < (c (G.edge x)).val) :
      (p (G.edge x) : Quad) ≠ (p x : Quad) := by
    have e := hi x h1
    have a : smallArc (p (G.edge x) - p x) := by unfold smallArc;omega
    have b := small_arc_live a
    rw [Int.cast_sub] at b
    exact sub_ne_zero.mp b
  refine ⟨fun x => fourTag (p x),fun x e => ?_,fun x => congrArg
      (fun v : ℤ => fourTag v) (hf x)⟩
  have eq : (p (G.edge x) : Quad) = (p x : Quad) := tag_injective e
  by_cases ht : (c x).val < (c (G.edge x)).val
  · exact past x ht eq
  have hn : (c (G.edge x)).val ≠ (c x).val := fun e => hc.apart x (Fin.ext e)
  have b := past (G.edge x)
  rw [G.plain_eq h] at b
  exact b (by omega) eq.symm

/-- No planarity needed for Minty's last step. The existence of a
    suitable directed order is the part that would use planarity. -/
theorem minty_goal_iff [Finite D] (h : G.Plain) :
    G.FourColorable ↔ ∃ c, Five G c ∧ Nonpositive (minty G c) := by
  constructor
  · rintro ⟨k,hk⟩
    let c := include4 ∘ k
    have hc : Five G c :=
      ⟨fun x e => hk.1 x (inject_four e),fun x => congrArg include4 (hk.2 x)⟩
    have nz (x : D) : (c x).val ≠ 0 :=
      fun e => exclude_zero (k x) (Fin.ext e)
    refine ⟨c,hc,(minty_iff h hc).mpr ⟨fun x => (c x).val,?_,?_⟩⟩
    · intro x
      simp only [hc.same]
    · intro x h1
      dsimp only
      have e := nz x
      have f := (c (G.edge x)).isLt
      omega
  · rintro ⟨c,hc,e⟩
    exact minty_colour h hc e

end Xinghan.Plane
