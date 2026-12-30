import CellNumbers

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Kempe (Link Two Adj Noncrossing switchAt)
variable {a b c d j : V} {m n u v w : Hue} {F : Tables V} {f : V → Hue}

lemma different_names (t : hasPair R a b f) (p : f a = v) (q : f b = u) (e : v ≠ u) :
    Link R f v u a b := by
  obtain ⟨h,k,l⟩ := t
  have ha := l.begins
  have hb := l.ends
  unfold Two at ha hb
  rw [p] at ha
  rw [q] at hb
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact (e (ha.trans hb.symm)).elim
  · rwa [ha,hb]
  · rw [ha,hb]
    have flip : Two f h k = Two f k h := funext fun _ => propext or_comm
    unfold Link at l
    rw [flip] at l
    exact l
  · exact (e (ha.trans hb.symm)).elim

lemma no_mixed_first (h : EndLocks R F a b m n) (um : u ≠ m) (un : u ≠ n) :
    entries (reachBins R F a b) a b n u = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f hf
  obtain ⟨t,p⟩ := Finset.mem_filter.mp hf
  obtain ⟨q,t⟩ := Finset.mem_filter.mp t
  exact h.first f q u um un p.2 (different_names t p.1 p.2 un.symm)

lemma no_mixed_last (h : EndLocks R F a b m n) (um : u ≠ m) (un : u ≠ n) :
    entries (reachBins R F a b) a b u m = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f hf
  obtain ⟨t,p⟩ := Finset.mem_filter.mp hf
  obtain ⟨q,t⟩ := Finset.mem_filter.mp t
  exact h.last f q u um un p.1 (different_names (has_sym.mp t) p.2 p.1 um.symm)

lemma in_reach (t : ∀ f ∈ F, binPair a b u v f → hasPair R a b f) :
    entries (reachBins R F a b) a b u v = entries F a b u v := by
  unfold entries
  congr 1
  ext f
  simp only [reachBins,Finset.mem_filter]
  exact ⟨fun i => ⟨i.1.1,i.2⟩,fun i => ⟨⟨i.1,t _ i.1 i.2⟩,i.2⟩⟩

theorem reach_locked (r : ArcFour R a c d b) (k : EndFamily R a c d b m n F)
    (w : FourNames m n u v) (h : EndLocks R F a b m n) :
    (reachBins R F a b).card = 6 * entries F a b u u := by
  have q := reverse_names w
  have hs : reachBins R F a b ⊆ F := Finset.filter_subset _ _
  have e := nine_cells r k w hs
  have eq := ten_cells r k w h
  have l := entries_le hs a b n m
  have uv : entries (reachBins R F a b) a b u v = entries F a b u v :=
    in_reach fun _ g t => ⟨_,_,four_link k w h g t⟩
  have vu : entries (reachBins R F a b) a b v u = entries F a b v u :=
    in_reach fun _ g t => ⟨_,_,four_link k q h g t⟩
  have uu : entries (reachBins R F a b) a b u u = entries F a b u u :=
    in_reach fun _ g t => ⟨_,_,h.both _ g _ _ w t⟩
  have vv : entries (reachBins R F a b) a b v v = entries F a b v v :=
    in_reach fun _ g t => ⟨_,_,h.both _ g _ _ q t⟩
  rw [eq.alt] at l
  rw [no_mixed_first h w.mu.symm w.nu.symm,no_mixed_first h w.mv.symm w.nv.symm,
    no_mixed_last h w.mu.symm w.nu.symm,no_mixed_last h w.mv.symm w.nv.symm,
    uv,vu,uu,vv,eq.uv,eq.vu,eq.vv] at e
  omega

end Xinghan.Plane
