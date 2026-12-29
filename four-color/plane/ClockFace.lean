import LongEven

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}


def smallArc (z : ℤ) : Prop := -3 ≤ z ∧ z ≤ 3 ∧ z ≠ 0

structure RigidSteps (G : Hypermap D) (d : D → ℤ) : Prop where
  short : ∀ x, smallArc (d x)
  flip : ∀ x, d (G.edge x) = -d x
  close : ∀ x, d x + d (G.node x) + d (G.node (G.node x)) = 0

/-- A face placement on an integer clock, specified up to whole turns.
    Each step at an edge must use one, two or three ticks in either sense. -/
structure ClockFace (G : Hypermap D) (n : ℤ) (k : D → ℤ) : Prop where
  same : ∀ x, k (G.face x) = k x
  near : ∀ x, ∃ d, smallArc d ∧ n ∣ k (G.edge x) - k x - d

lemma small_arc_live {a : ℤ} (h : smallArc a) : (a : Quad) ≠ 0 := by
  unfold smallArc at h
  have e : a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem reduce_four {d : D → ℤ} (e : RigidSteps G d) :
    Flow4 G (fun x => (d x : Quad)) := by
  refine ⟨fun x => small_arc_live (e.short x),?_,?_⟩
  · intro x
    rw [e.flip,Int.cast_neg]
  · intro x
    rw [←Int.cast_add,←Int.cast_add,e.close,Int.cast_zero]

variable {n : ℤ} {k : D → ℤ} [Fintype D]

/-- On a three-step circuit the signed sum has absolute value at most
    nine. If the circumference is larger than nine it cannot wrap. -/
theorem unwrap_clock (h : G.PlainCubic) (big : 10 ≤ n) (hk : ClockFace G n k) :
    ∃ d, RigidSteps G d ∧ ∀ x, n ∣ k (G.edge x) - k x - d x := by
  let d := fun x => Classical.choose (hk.near x)
  have hs (x : D) : smallArc (d x) := (Classical.choose_spec (hk.near x)).1
  have ht (x : D) : n ∣ k (G.edge x) - k x - d x := (Classical.choose_spec (hk.near x)).2
  refine ⟨d,⟨hs,?_,?_⟩,ht⟩
  · intro x
    have e := Int.dvd_add (ht x) (ht (G.edge x))
    rw [G.plain_eq h.plain] at e
    have h1 := hs x
    have h2 := hs (G.edge x)
    unfold smallArc at h1 h2
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e (by omega)
    omega
  · intro x
    have hb (y : D) : k (G.edge (G.node y)) = k y := by
      rw [← hk.same (G.edge (G.node y)),G.nodeK]
    have he : k (G.edge x) = k (G.node (G.node x)) := by
      have q := hb (G.node (G.node x))
      rwa [G.cubic_eq h.cubic] at q
    have e := Int.dvd_add (Int.dvd_add (ht x) (ht (G.node x))) (ht (G.node (G.node x)))
    rw [hb,hb,he] at e
    have h1 := hs x
    have h2 := hs (G.node x)
    have h3 := hs (G.node (G.node x))
    unfold smallArc at h1 h2 h3
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e (by omega)
    omega

theorem no_local_wrap (h : G.PlainCubic) (big : 10 ≤ n) (hk : ClockFace G n k) :
    ∃ d, RigidSteps G d := by
  obtain ⟨d,hd,_⟩ := unwrap_clock h big hk
  exact ⟨d,hd⟩

theorem on_clock (hp : G.Planar) (h : G.PlainCubic) (big : 10 ≤ n)
    (hk : ClockFace G n k) : G.FourColorable := by
  obtain ⟨d,hd⟩ := no_local_wrap h big hk
  exact colour_cyclic hp h (reduce_four hd)

def slot4 : Color → ℤ
  | Color0 => 0
  | Color1 => 1
  | Color2 => 2
  | Color3 => 3

lemma slot4_diff : ∀ a b, a ≠ b → smallArc (slot4 a - slot4 b) := by
  unfold smallArc
  decide

theorem clock_iff (hp : G.Planar) (h : G.PlainCubic) (big : 10 ≤ n) :
    G.FourColorable ↔ ∃ k, ClockFace G n k := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨slot4 ∘ c,fun x => congrArg slot4 (hc.2 x),fun x =>
      ⟨_,slot4_diff _ _ (hc.1 x),?_⟩⟩
    simp
  · rintro ⟨k,hk⟩
    exact on_clock hp h big hk

end Xinghan.Plane
