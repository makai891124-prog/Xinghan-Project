import EndLocks

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Kempe (Link Two Adj Noncrossing switchAt)
variable {a b c d j : V} {m n u v w : Hue} {F : Tables V} {f : V → Hue}

lemma off_empty (h : EndLocks R F a b m n) : entries F a b n m = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f t
  obtain ⟨q,t⟩ := Finset.mem_filter.mp t
  exact h.stop _ q t

structure CellNumbers (F : Tables V) (a b : V) (m n u v : Hue) (g : ℕ) : Prop where
  alt : entries F a b n m = 0
  nu : entries F a b n u = g
  nv : entries F a b n v = g
  um : entries F a b u m = g
  vm : entries F a b v m = g
  uv : entries F a b u v = 2 * g
  vu : entries F a b v u = 2 * g
  uu : entries F a b u u = g
  vv : entries F a b v v = g

theorem ten_cells (r : ArcFour R a c d b) (k : EndFamily R a c d b m n F)
    (w : FourNames m n u v) (h : EndLocks R F a b m n) :
    CellNumbers F a b m n u v (entries F a b u u) := by
  have z := off_empty h
  have l := unlock_left k r.right w.mn.symm w.mu.symm (fun f p => h.first _ p _ w.mu.symm w.nu.symm)
  have t := unlock_left k r.right w.mn.symm w.mv.symm (fun f p => h.first _ p _ w.mv.symm w.nv.symm)
  have y := unlock_right k r h w.mu.symm w.nu.symm w.mn
  have f := unlock_right k r h w.mv.symm w.nv.symm w.mn
  have eq := Nat.le_antisymm (join_sides k (reverse_names w) h) (join_sides k w h)
  have p := square_balance k r w.mn.symm w.nv w.mu.symm w.uv
  have q := square_balance k r w.mn.symm w.nu w.mv.symm w.uv.symm
  exact ⟨z,l,t.trans eq,y,f.trans eq,by omega,by omega,rfl,eq⟩

theorem ten_size (r : ArcFour R a c d b) (k : EndFamily R a c d b m n F)
    (w : FourNames m n u v) (h : EndLocks R F a b m n) :
    F.card = 10 * entries F a b u u := by
  have t := ten_cells r k w h
  rw [grid_identity r k w,t.vv,t.uv,t.vu,t.alt]
  omega

lemma four_link (k : EndFamily R a c d b m n F)
    (w : FourNames m n u v) (h : EndLocks R F a b m n) (g : f ∈ F) (j : binPair a b u v f) :
    Link R f u v a b := by
  by_contra no
  have q := k.stable f g _ (.inl rfl) u v (keep_off _ (k.fixC _ g) w.mu.symm w.mv.symm)
    (keep_off _ (k.fixD _ g) w.nu.symm w.nv.symm)
  have l := h.both _ q v u (reverse_names w)
    ⟨(switch_read _ _ _ _).mpr j.1,(keep_far no).trans j.2⟩
  apply no
  apply (Kempe.link_switchAt_iff _ _ _ _ _ _ _).mp
  have flip (t : V → Hue) : Two t v u = Two t u v := funext fun i => propext or_comm
  unfold Link at l
  rw [flip] at l
  exact l

end Xinghan.Plane
