import EndConnection

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Kempe (Link Two Adj Noncrossing switchAt)
variable {a b c d j : V} {m n u v w : Hue} {F : Tables V} {f : V → Hue}

/-- The same two names at the ends. Swapping these names must reach
    the other end, while a switch involving a middle name must not. -/
structure EndLocks (R : V → V → Prop) (F : Tables V) (a b : V) (m n : Hue) : Prop where
  stop : ∀ f ∈ F, ¬binPair a b n m f
  first : ∀ f ∈ F, ∀ u, u ≠ m → u ≠ n → f b = u → ¬Link R f n u a b
  last : ∀ f ∈ F, ∀ u, u ≠ m → u ≠ n → f a = u → ¬Link R f m u b a
  both : ∀ f ∈ F, ∀ u v, FourNames m n u v → binPair a b u u f → Link R f u v a b

lemma unlock_left (k : EndFamily R a c d b m n F) (r : Adj R d b) (nm : n ≠ m)
    (um : u ≠ m) (stop : ∀ f ∈ F, f b = u → ¬Link R f n u a b) :
    entries F a b n u = entries F a b u u := by
  let U := F.filter fun f => f b = u
  have stable (f : V → Hue) (h : f ∈ U) : switchAt R f n u a ∈ U := by
    obtain ⟨p,g⟩ := Finset.mem_filter.mp h
    have t := stop _ p g
    have q : ¬Link R f n u a d := fun e => t (e.step r (.inr g))
    exact Finset.mem_filter.mpr ⟨k.stable _ p _ (.inl rfl) _ _ (keep_off m (k.fixC _ p) nm um)
      ((keep_far q).trans (k.fixD _ p)),(keep_far t).trans g⟩
  have e (v : Hue) : siteCount U a v = entries F a b v u := by
    unfold siteCount entries U
    congr 1
    ext f
    simp only [Finset.mem_filter,binPair]
    tauto
  exact (e n).symm.trans ((equal_by_switch stable).trans (e u))

lemma unlock_right (k : EndFamily R a c d b m n F) (r : ArcFour R a c d b)
    (h : EndLocks R F a b m n) (um : u ≠ m) (un : u ≠ n) (mn : m ≠ n) :
    entries F a b u m = entries F a b u u := by
  have t := unlock_left (end_reflect k) r.left.symm mn un (fun f p => h.last f p u um un)
  rwa [entries_reflect,entries_reflect F a b u u] at t

lemma reverse_names (h : FourNames m n u v) : FourNames m n v u :=
  ⟨h.mn,h.mv,h.mu,h.nv,h.nu,h.uv.symm⟩

lemma join_sides (k : EndFamily R a c d b m n F) (w : FourNames m n u v)
    (h : EndLocks R F a b m n) :
    entries F a b u u ≤ entries F a b v v := by
  apply Finset.card_le_card_of_injOn (fun f => switchAt R f u v a)
  · intro f t
    obtain ⟨g,l⟩ := Finset.mem_filter.mp t
    have y := h.both f g u v w l
    refine Finset.mem_filter.mpr ⟨k.stable _ g _ (.inl rfl) _ _
      (keep_off m (k.fixC _ g) w.mu.symm w.mv.symm)
      (keep_off n (k.fixD _ g) w.nu.symm w.nv.symm),(switch_read f a u v).mpr l.1,?_⟩
    change switchAt R f u v a b = v
    rw [Kempe.switchAt,Kempe.paint_in y,l.2,Kempe.flip_left]
  · intro f _ g _ q
    exact (Kempe.switchAt_twice R f u v a).symm.trans
      ((congrArg (fun j => switchAt R j u v a) q).trans (Kempe.switchAt_twice R g u v a))

end Xinghan.Plane
