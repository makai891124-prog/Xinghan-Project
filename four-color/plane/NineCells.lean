import SquareBalance

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Kempe (Link Two Adj Noncrossing switchAt)
variable {a b c d j : V} {m n u v w : Hue} {F : Tables V} {f : V → Hue}

structure FourNames (m n u v : Hue) : Prop where
  mn : m ≠ n
  mu : m ≠ u
  mv : m ≠ v
  nu : n ≠ u
  nv : n ≠ v
  uv : u ≠ v

lemma choose_names (mn : m ≠ n) : ∃ u v, FourNames m n u v := by
  obtain ⟨u,um,un,_⟩ := Kempe.three_miss m n m
  obtain ⟨v,vm,vn,vu⟩ := Kempe.three_miss m n u
  exact ⟨u,v,mn,um.symm,vm.symm,un.symm,vn.symm,vu.symm⟩

lemma four_cover (h : FourNames m n u v) (w : Hue) : w = m ∨ w = n ∨ w = u ∨ w = v := by
  let g : Bool × Bool → Hue := fun i => if i.1 then (if i.2 then v else u)
    else (if i.2 then n else m)
  have d : Kempe.Distinct g (false,false) (false,true) (true,false) (true,true) :=
    ⟨h.mn,h.mu,h.mv,h.nu,h.nv,h.uv⟩
  exact d.covers w

lemma unit_row (h : FourNames m n u v) (l r : Hue) (pl : l ≠ m) (pr : r ≠ n) :
    1 = tally (l = n ∧ r = m) +
      tally (l = n ∧ r = u) + tally (l = n ∧ r = v) +
      tally (l = u ∧ r = m) + tally (l = v ∧ r = m) +
      tally (l = u ∧ r = v) + tally (l = v ∧ r = u) +
      tally (l = u ∧ r = u) + tally (l = v ∧ r = v) := by
  have L := (four_cover h l).resolve_left pl
  have B := (four_cover h r).imp_right (fun z => z.resolve_left pr)
  rcases L with rfl|rfl|rfl <;> rcases B with rfl|rfl|rfl <;>
    simp [tally,h.mu,h.mv,h.nu,h.nv,h.uv,h.mu.symm,h.mv.symm,h.nu.symm,h.nv.symm,h.uv.symm]

theorem nine_cells (r : ArcFour R a c d b) (k : EndFamily R a c d b m n F)
    (h : FourNames m n u v) {U : Tables V} (p : U ⊆ F) :
    U.card = entries U a b n m + entries U a b n u + entries U a b n v +
      entries U a b u m + entries U a b v m + entries U a b u v + entries U a b v u +
      entries U a b u u + entries U a b v v := by
  unfold entries
  have q : U.card = ∑ _f ∈ U, (1 : ℕ) := by simp
  simp only [Finset.card_filter,←Finset.sum_add_distrib]
  refine q.trans (Finset.sum_congr rfl ?_)
  intro f hf
  have t := k.valid f (p hf)
  refine unit_row h (f a) (f b) ?_ ?_
  · rw [← k.fixC _ (p hf)]
    exact adj_tone t r.left
  · rw [← k.fixD _ (p hf)]
    exact (adj_tone t r.right).symm

theorem grid_identity (r : ArcFour R a c d b) (k : EndFamily R a c d b m n F)
    (h : FourNames m n u v) :
    F.card = entries F a b u u + entries F a b v v +
      2 * (entries F a b u v + entries F a b v u) + 3 * entries F a b n m := by
  have s := nine_cells r k h (Finset.Subset.refl F)
  have t := square_balance k r h.mn.symm h.nv h.mu.symm h.uv
  have q := square_balance k r h.mn.symm h.nu h.mv.symm h.uv.symm
  omega

end Xinghan.Plane
