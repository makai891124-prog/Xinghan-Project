import PeakDensity
namespace Xinghan.Absorb
open PrimeStep PeakDescent Orbit Finset
open scoped Classical
variable {B m x r : ℕ}

theorem retained (h : m ∈ keep B) (b : x ≤ B) (p : Link B m x) : x ∈ part B m := by
  obtain ⟨a,l⟩ := mem_filter.mp h
  have pos := (mem_filter.mp a).2.1
  refine mem_filter.mpr ⟨dm.mpr ⟨b,?_⟩,p⟩
  intro g
  have := l 0 (p.trans (subpath b g))
  omega

theorem pool (h : m ∈ keep B) :
    (part B m).biUnion (parents B) = (part B m).filter (fun x => ¬Root x) := by
  ext r
  constructor
  · intro hr
    obtain ⟨y,hy,e⟩ := mem_biUnion.mp hr
    obtain ⟨b,f⟩ := pm.mp e
    refine mem_filter.mpr ⟨retained h b (.up f b (mem_filter.mp hy).2),?_⟩
    exact fun k => k.2 ((split_iff k.1).mpr ⟨y,f⟩)
  intro hr
  obtain ⟨c,g⟩ := mem_filter.mp hr
  obtain ⟨i,p⟩ := mem_filter.mp c
  have b := (dm.mp i).1
  have a := (mem_filter.mp (mem_filter.mp h).1).2.1
  have v : 2 < r := a.trans_le ((mem_filter.mp h).2 r p)
  obtain ⟨y,f⟩ := (split_iff v).mp (Classical.byContradiction fun u => g ⟨v,u⟩)
  exact mem_biUnion.mpr ⟨y,retained h (f.lt.le.trans b) (.down f b p),pm.mpr ⟨b,f⟩⟩

theorem exact_bill (h : m ∈ keep B) :
    ((part B m).biUnion (parents B)).card + ((part B m).filter Root).card =
    (part B m).card := by
  rw [pool h,add_comm]
  exact card_filter_add_card_filter_not Root

theorem combined (B : ℕ) :
    ∑ m ∈ keep B, (((part B m).biUnion (parents B)).card +
       ((part B m).filter Root).card) ≤ (dark B).card := by
  rw [sum_congr (s₂:= keep B) (g:=fun m => (part B m).card) rfl
    (fun m hm => exact_bill hm),← card_biUnion (separated B)]
  apply card_le_card
  intro x hx
  obtain ⟨m,_,i⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp i).1

theorem no_room (b : x ≤ B) (miss : ¬Cap B x) :
    (parents B x).card < (dark B).card := by
  obtain ⟨m,p,l⟩ := least B x
  have a := (l x p.symm).trans b
  have pos : 0 < m := by
    by_contra! hn
    have e : m = 0 := by omega
    subst m
    exact miss (link_zero.mp p.symm)
  have k : m ∈ keep B := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),l.root a pos⟩,l⟩
  have s : parents B x ⊆ (part B m).biUnion (parents B) :=
    fun r hr => mem_biUnion.mpr ⟨x,retained k b p.symm,hr⟩
  have f : ((part B m).filter Root).Nonempty :=
    ⟨m, mem_filter.mpr ⟨retained k a .stop,l.root a pos⟩⟩
  have i := card_pos.mpr f
  have j := card_le_card (show part B m ⊆ dark B from filter_subset _ _)
  have n := exact_bill k
  have v := card_le_card s
  omega

end Xinghan.Absorb
