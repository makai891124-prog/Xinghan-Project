import PeakBill
namespace Xinghan.Absorb
open PrimeStep PeakDescent Orbit Finset
open scoped Classical
variable {r H x m : ℕ}

/-- A choice-free label on each child. -/
noncomputable def mark (B x : ℕ) : ℕ := Nat.find (least B x)

theorem mark_eq (h : Low (r-1) m) (t : Link (r-1) m x) :
    mark (r-1) x = m := by
  have a := Nat.find_spec (least (r-1) x)
  exact le_antisymm (a.2 _ (a.1.symm.trans t.symm)) (h _ (t.trans a.1))

noncomputable def tailLoss (r H : ℕ) := (batch r).filter fun m => r ≤ m+H
def smallPrime (r H : ℕ) :=
  (Icc 3 H).filter fun q => q ≤ r ∧ q.Prime ∧ (2*r-q).Prime

theorem assign (d : Death r m) (b : r ≤ m+H) :
    ∃ q ∈ smallPrime r H, mark (r-1) (r-q) = m ∧ q ≤ r-m := by
  have a := d.root.1
  obtain ⟨⟨l,u,f,t⟩,_⟩ := rule.mp d
  have j := l _ t
  have e := f.lt
  obtain ⟨hp,hq,k⟩ := f.form (by omega)
  refine ⟨r-u,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,hq,?_⟩,?_,by omega⟩
  · rwa [show 2*r-(r-u)=r+u by omega]
  rw [show r-(r-u)=u by omega]
  exact mark_eq l t

theorem near_count (r H : ℕ) :
    (tailLoss r H).card ≤ (smallPrime r H).card := by
  have sub : tailLoss r H ⊆ (smallPrime r H).image (fun q => mark (r-1) (r-q)) := by
    intro m h
    obtain ⟨u,b⟩ := mem_filter.mp h
    obtain ⟨q,f,e,_⟩ := assign (bm.mp u) b
    exact mem_image.mpr ⟨q,f,e⟩
  exact (card_le_card sub).trans card_image_le

theorem stamp (d : Death r m) : m+3 ≤ r := by
  have e := d.1
  obtain ⟨q,h,_,u⟩ := assign d (show r ≤ m+r by omega)
  have := (mem_Icc.mp (mem_filter.mp h).1).1
  omega

end Xinghan.Absorb

#print axioms Xinghan.Absorb.near_count

