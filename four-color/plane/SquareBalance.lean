import EndFamily

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Kempe (Link Two Adj Noncrossing switchAt)
variable {a b c d j : V} {m n u v w : Hue} {F : Tables V} {f : V → Hue}

lemma right_bins (k : EndFamily R a c d b m n F) (r : ArcFour R a c d b)
    (nm : n ≠ m) (nv : n ≠ v) (um : u ≠ m) (uv : u ≠ v) (ww : w = n ∨ w = u) :
    let T := F.filter fun f => Link R f n u a d
    entries T a b w m = entries T a b w v := by
  let L := fun f => Link R f n u a d
  let B := (F.filter L).filter fun f => f a = w
  have cls (f) (hf : f ∈ B) : switchAt R f m v b ∈ B := by
    obtain ⟨hf,fa⟩ := Finset.mem_filter.mp hf
    obtain ⟨hf,h⟩ := Finset.mem_filter.mp hf
    have g := (keep_far (no_two_pairs r nm nv um uv h)).trans (k.fixC _ hf)
    have e := keep_off (R:=R) (j:=b) n (k.fixD _ hf) nm.symm nv.symm
    have t := (Kempe.link_other_switchAt_iff nm.symm um.symm nv.symm uv.symm R f b a d).mpr h
    have mw : m ≠ w := by rcases ww with rfl|rfl;exact nm.symm;exact um.symm
    have vw : v ≠ w := by rcases ww with rfl|rfl;exact nv.symm;exact uv.symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨k.stable _ hf _ (.inr rfl) _ _ g e,t⟩,
      keep_off w fa mw vw⟩
  have eq := equal_by_switch cls
  have convert' (t : Hue) : siteCount B b t = entries (F.filter L) a b w t := by
    unfold entries siteCount B
    congr 1
    ext f
    simp only [Finset.mem_filter,binPair,and_assoc]
  exact (convert' m).symm.trans (eq.trans (convert' v))

lemma split_bins (F : Tables V) (a b : V) (u v : Hue) (P : (V → Hue) → Prop) :
    entries F a b u v = entries (F.filter P) a b u v +
      entries (F.filter fun f => ¬P f) a b u v := by
  unfold entries
  simp only [Finset.filter_filter,Finset.card_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : P f <;> simp [h]

theorem square_balance (k : EndFamily R a c d b m n F) (r : ArcFour R a c d b)
    (nm : n ≠ m) (nv : n ≠ v) (um : u ≠ m) (uv : u ≠ v) :
    entries F a b n m + entries F a b u v = entries F a b n v + entries F a b u m := by
  let P := fun f => Link R f n u a d
  rw [split_bins F a b n m P,split_bins F a b u v P,split_bins F a b n v P,split_bins F a b u m P]
  have p := left_bins k nm um nm um
  have q := left_bins k nm um nv uv
  have t := right_bins k r nm nv um uv (.inl rfl)
  have s := right_bins k r nm nv um uv (.inr rfl)
  dsimp only [P] at *
  exact (show ∀ x y z w r s t l : ℕ, y = l → w = s → x = r → z = t →
    x + y + (z + w) = r + s + (t + l) by intros;omega) _ _ _ _ _ _ _ _ p q.symm t s.symm

end Xinghan.Plane
