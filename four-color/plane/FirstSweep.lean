import MovesAt

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Kempe (Link Two Adj Noncrossing switchAt)
variable {a b c d j : V} {m n u v w : Hue} {F : Tables V} {f : V → Hue}
variable {g y : V → Hue} {l t : ℕ}

def sweep (R : V → V → Prop) (a : V) (v n u : Hue) (g : V → Hue) :=
  switchAt R (switchAt R g v n a) n u a

lemma at_inj (R : V → V → Prop) (u v : Hue) (a : V) :
    Function.Injective (fun g => switchAt R g u v a) :=
  Function.Involutive.injective (fun f => Kempe.switchAt_twice R f u v a)

lemma sweep_inj (R : V → V → Prop) (a : V) (v n u : Hue) :
    Function.Injective (sweep R a v n u) :=
  (at_inj R n u a).comp (at_inj R v n a)

lemma first_pivot (r : ArcFour R a c d b) (p : Kempe.Proper R f)
    (w : FourNames (f c) (f d) u v) (h : MovesAt R a c d b f t g)
    (e : binPair a b v v g) (l : ¬hasPair R a b g) :
    let k := switchAt R g v (f d) a
    MovesAt R a c d b f (t+1) k ∧ binPair a b (f d) v k := by
  have i := h.valid p
  have nb : ¬Link R g v (f d) a b := fun t => l ⟨_,_,t⟩
  have nd : ¬Link R g v (f d) a d := fun t => nb (t.step r.right (.inl e.2))
  exact ⟨.take h (.inl rfl)
    ((keep_off _ i.2.1 w.mv.symm w.mn.symm).trans i.2.1.symm) (keep_far nd),
    (switch_read _ _ _ _).mpr e.1,(keep_far nb).trans e.2⟩

lemma middle_required (r : ArcFour R a c d b) (p : Kempe.Proper R f)
    (w : FourNames (f c) (f d) u v) (h : MovesAt R a c d b f t g)
    (e : binPair a b (f d) v g) (no : noArrival R a c d b f (t+1)) :
    Link R g (f c) v b c := by
  by_contra q
  have i := h.valid p
  have next : MovesAt R a c d b f (t+1) (switchAt R g (f c) v b) :=
    .take h (.inr rfl) (keep_far q)
      ((keep_off _ i.2.2 w.mn w.nv.symm).trans i.2.2.symm)
  apply no _ next
  have j := next.valid p
  have y : switchAt R g (f c) v b b = f c := by
    have here : Link R g (f c) v b b := .start (.inr e.2)
    rw [Kempe.switchAt,Kempe.paint_in here,e.2,Kempe.flip_right]
  exact any_alternating r ((keep_off _ e.1 w.mn w.nv.symm).trans j.2.2.symm)
    (y.trans j.2.1.symm)

/-- Two end switches send an equal pair to a row with four different
    colours. The other two positions are joined by a two-colour path. -/
theorem first_sweep (r : ArcFour R a c d b) (p : Kempe.Proper R f)
    (w : FourNames (f c) (f d) u v) (h : MovesAt R a c d b f t g)
    (e : binPair a b v v g) (no : noArrival R a c d b f (t+2)) :
    let k := sweep R a v (f d) u g
    MovesAt R a c d b f (t+2) k ∧ binPair a b u v k ∧ Link R k (f c) v b c := by
  obtain ⟨j,q⟩ := first_pivot r p w h e (no _ (h.extend (by omega)))
  have g := middle_required r p w j q no
  have l := j.valid p
  have nd := fun u => no_two_pairs r w.mn.symm w.nv w.mu.symm w.uv u g
  exact ⟨.take j (.inl rfl)
    ((keep_off _ l.2.1 w.mn.symm w.mu.symm).trans l.2.1.symm) (keep_far nd),
    ⟨(switch_read _ _ _ _).mpr q.1,keep_off _ q.2 w.nv w.uv⟩,
    (Kempe.link_other_switchAt_iff w.mn.symm w.nv w.mu.symm w.uv _ _ _ _ _).mpr g⟩

end Xinghan.Plane
