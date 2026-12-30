import ColourPair

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}
open Fin.CommRing
variable {E H : Finset (V × V)}
variable [Fintype V]

omit [Fintype V] in
lemma divide_site (F : Tables V) (v : Hue) (a : V) (P : (V → Hue) → Prop) :
    siteCount F a v =
      siteCount (F.filter P) a v + siteCount (F.filter fun f => ¬ P f) a v := by
  unfold siteCount
  simp only [Finset.filter_filter]
  rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  by_cases u : P f <;> by_cases t : f a = v <;> simp [u,t]

theorem unlinked_balance (n : v ≠ black) (a b : V) (E : Finset (V × V)) :
    let P := (properBatch K b E).filter (fun f => ¬ colourRoute E a b v f)
    siteCount P a white = siteCount P a v := by
  apply equal_by_switch (R:=byList E)
  intro f hf
  obtain ⟨h,u⟩ := Finset.mem_filter.mp hf
  obtain ⟨m,g⟩ := batch_mem.mp h
  refine Finset.mem_filter.mpr ⟨batch_mem.mpr ⟨⟨?_,?_⟩,Kempe.switchAt_proper g _ _ _⟩,
    mt (Kempe.link_switchAt_iff _ _ _ _ _ _ _).mp u⟩
  · exact (Kempe.paint_out (x:=b) (c:=f) (a:=white) (b:=v)
      (U:=Kempe.Link (byList E) f white v a) u).trans m.1
  · exact fun j => (Kempe.outside_paint_iff two_tones n _ _ _).trans (m.2 _)

omit [Fintype V] in
lemma three_lights (m : u ≠ black) :
    (1 : ℕ) = (if u = white then 1 else 0) + (if u = red then 1 else 0) +
      (if u = blue then 1 else 0) := by
  rcases u with ⟨_ | _,_ | _⟩
  · exact False.elim (m rfl)
  all_goals decide

lemma remaining_size (n : a ∉ K) (nv : v ≠ black) (nw : v ≠ white)
    (b : V) (E : Finset (V × V)) :
    let F := properBatch K b E
    F.card = siteCount F a white + 2 * siteCount F a v := by
  let F := properBatch K b E
  have size : F.card = siteCount F a white + siteCount F a red + siteCount F a blue := by
    unfold siteCount
    rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,←Finset.sum_add_distrib,
      ←Finset.sum_add_distrib]
    have o : F.card = ∑ _f ∈ F, (1 : ℕ) := by simp
    exact o.trans (Finset.sum_congr rfl (fun f h =>
      three_lights (mt ((batch_mem.mp h).1.2 _).mp n)))
  have a1 : siteCount F a red = siteCount F a v := other_names nv (by decide) nw (by decide) a
  have a2 : siteCount F a blue = siteCount F a v := other_names nv (by decide) nw (by decide) a
  rw [a1,a2,add_assoc,←two_mul] at size
  exact size

end Xinghan.Plane
