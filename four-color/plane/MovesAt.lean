import WheelFraction

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Kempe (Link Two Adj Noncrossing switchAt)
variable {a b c d j : V} {m n u v w : Hue} {F : Tables V} {f : V → Hue}
variable {g y : V → Hue} {l t : ℕ}

/-- Upper bound on the number of end switches. Waiting one step is allowed. -/
inductive MovesAt (R : V → V → Prop) (a c d b : V) (f : V → Hue) :
    ℕ → (V → Hue) → Prop
  | root : MovesAt R a c d b f 0 f
  | idle {k : ℕ} {g} (prev : MovesAt R a c d b f k g) : MovesAt R a c d b f (k+1) g
  | take {k : ℕ} {g} {j : V} {u v : Hue} (prev : MovesAt R a c d b f k g)
      (side : j = a ∨ j = b) (one : switchAt R g u v j c = g c)
      (two : switchAt R g u v j d = g d) :
      MovesAt R a c d b f (k+1) (switchAt R g u v j)

lemma MovesAt.extend (h : MovesAt R a c d b f t g) (e : t ≤ l) :
    MovesAt R a c d b f l g := by
  induction e with
  | refl => exact h
  | step _ ih => exact ih.idle

lemma MovesAt.valid (h : MovesAt R a c d b f t g) (p : Kempe.Proper R f) :
    Kempe.Proper R g ∧ g c = f c ∧ g d = f d := by
  induction h with
  | root => exact ⟨p,rfl,rfl⟩
  | idle _ ih => exact ih
  | take _ _ u v ih =>
    exact ⟨Kempe.switchAt_proper ih.1 _ _ _,u.trans ih.2.1,v.trans ih.2.2⟩

lemma MovesAt.swapEnds (h : MovesAt R a c d b f t g) : MovesAt R b d c a f t g := by
  induction h with
  | root => exact .root
  | idle _ ih => exact ih.idle
  | take _ s u v ih => exact .take ih s.symm v u

def noArrival (R : V → V → Prop) (a c d b : V) (f : V → Hue) (l : ℕ) :=
  ∀ g, MovesAt R a c d b f l g → ¬hasPair R a b g

lemma noArrival.before (h : noArrival R a c d b f l) (p : t ≤ l) :
    noArrival R a c d b f t := fun _ q => h _ (q.extend p)

lemma noArrival.same_from_back (z : noArrival R a c d b f l) :
    noArrival R b d c a f l :=
  fun _ t q => z _ t.swapEnds (has_sym.mp q)

lemma arc_reverse (r : ArcFour R a c d b) : ArcFour R b d c a := by
  refine ⟨r.right.symm,r.mid.symm,r.left.symm,?_⟩
  rintro ⟨P,Q,h,q,w⟩
  exact r.order ⟨Q,P,Reduction.reverse_walk q,Reduction.reverse_walk h,fun _ y x => w _ x y⟩

lemma any_alternating (r : ArcFour R a c d b) (h : f a = f d) (q : f b = f c) :
    hasPair R a b f :=
  ⟨f d,f c,.step (.step (.step (.start (.inl h)) r.left (.inr rfl))
    r.mid (.inl rfl)) r.right (.inr q)⟩

lemma join_start (r : ArcFour R a c d b) (p : Kempe.Proper R f) (no : ¬hasPair R a b f)
    (t : f b ≠ f c) :
    ∃ g, MovesAt R a c d b f 1 g ∧ g a = g b := by
  have h : ¬ Link R f (f a) (f b) a b := fun q => no ⟨_,_,q⟩
  have nd : ¬ Link R f (f a) (f b) a d := fun q => h (q.step r.right (.inr rfl))
  exact ⟨_,.take .root (.inl rfl) (keep_off _ rfl (adj_tone p r.left) t) (keep_far nd),
    ((switch_read _ _ _ _).mpr rfl).trans (keep_far h).symm⟩

theorem equal_first (r : ArcFour R a c d b) (p : Kempe.Proper R f) (no : ¬hasPair R a b f) :
    ∃ g, MovesAt R a c d b f 1 g ∧ g a = g b := by
  by_cases u : f b = f c
  · have t : f a ≠ f d := fun h => no (any_alternating r h u)
    obtain ⟨g,h,t⟩ := join_start (arc_reverse r) p (mt has_sym.mp no) t
    exact ⟨g,h.swapEnds,t.symm⟩
  exact join_start r p no u

end Xinghan.Plane
