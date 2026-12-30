import SilentBins

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Kempe (Link Two Adj Noncrossing switchAt)
variable {a b c d j : V} {m n u v w : Hue} {F : Tables V} {f : V → Hue}

def reachBins (R : V → V → Prop) (F : Tables V) (a b : V) :=
  F.filter (hasPair R a b)

lemma silent_account (R : V → V → Prop) (F : Tables V) (a b : V) :
    (reachBins R F a b).card + (mute R F a b).card = F.card :=
  Finset.card_filter_add_card_filter_not (hasPair R a b)

lemma entries_le {U : Tables V} (p : U ⊆ F) (a b : V) (u v : Hue) :
    entries U a b u v ≤ entries F a b u v :=
  Finset.card_le_card (fun _ t => Finset.mem_filter.mpr
    ⟨p (Finset.mem_filter.mp t).1,(Finset.mem_filter.mp t).2⟩)

lemma switch_other_end (k : EndFamily R a c d b m n F) (r : ArcFour R a c d b)
    (un : u ≠ n) (mn : m ≠ n) :
    entries (mute R F a b) a b u u ≤ entries F a b u m := by
  have q := switch_equal (end_reflect k) r.left.symm un mn
  rwa [entries_reflect,entries_reflect F,mute_reflect] at q

theorem silent_lower (r : ArcFour R a c d b) (k : EndFamily R a c d b m n F)
    (h : FourNames m n u v) :
    2 * (entries (mute R F a b) a b u u + entries (mute R F a b) a b v v) ≤
      entries F a b u v + entries F a b v u + 2 * entries F a b n m := by
  have g := switch_equal k r.right h.mu.symm h.mn.symm
  have j := switch_equal k r.right h.mv.symm h.mn.symm
  have l := switch_other_end k r h.nu.symm h.mn
  have s := switch_other_end k r h.nv.symm h.mn
  have t := square_balance k r h.mn.symm h.nv h.mu.symm h.uv
  have q := square_balance k r h.mn.symm h.nu h.mv.symm h.uv.symm
  omega

theorem silent_upper (k : EndFamily R a c d b m n F) (h : FourNames m n u v) :
    entries (mute R F a b) a b u v + entries (mute R F a b) a b v u ≤
      entries F a b u u + entries F a b v v := by
  have y := switch_different k h.mu.symm h.mv.symm h.nu.symm h.nv.symm
  have z := switch_different k h.mv.symm h.mu.symm h.nv.symm h.nu.symm
  omega

theorem limited_silence (r : ArcFour R a c d b) (k : EndFamily R a c d b m n F)
    (h : FourNames m n u v) :
    (mute R F a b).card ≤
      (entries (mute R F a b) a b u u + entries (mute R F a b) a b v v) +
      (entries (mute R F a b) a b u v + entries (mute R F a b) a b v u) +
      (entries F a b u v + entries F a b v u + 2 * entries F a b n m) := by
  have sub : mute R F a b ⊆ F := Finset.filter_subset _ _
  have e := nine_cells r k h sub
  have y := full_arc r k
  have i := entries_le sub a b n u
  have j := entries_le sub a b n v
  have l := entries_le sub a b u m
  have s := entries_le sub a b v m
  have t := square_balance k r h.mn.symm h.nv h.mu.symm h.uv
  have q := square_balance k r h.mn.symm h.nu h.mv.symm h.uv.symm
  omega

end Xinghan.Plane
