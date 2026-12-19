import RowBridge

namespace Xinghan.PrimeRows
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate Finset
open scoped Classical

variable {p q r m x y a b t N : ℕ}

def Inside (p x : ℕ) : Prop :=
  ∃ r m, Trapped r m ∧ r+m=p ∧ Link p m x

theorem Inside.unique (a : Inside p x) (b : Inside q x) : p=q := by
  obtain ⟨r,m,u,rfl,h⟩ := a
  obtain ⟨s,n,v,rfl,k⟩ := b
  exact same_rank u h v k

theorem Inside.outer (h : Inside p x) (l : 7*x ≤ 6*p) : Outer x := by
  obtain ⟨r,m,g,rfl,w⟩ := h
  have a := (g.2 _ w).1
  refine ⟨a,fun y e => ?_⟩
  have := g.nochild w ((ray_iff a).mpr e)
  omega

theorem Inside.root (h : Inside p x) (l : 2*x ≤ p) : Root x := by
  obtain ⟨r,m,g,rfl,w⟩ := h
  exact g.small w l

theorem Inside.parent (h : Inside p x) (e : Shift x q) (l : x+q ≤ p) :
    Inside p (x+q) := by
  obtain ⟨r,m,g,rfl,w⟩ := h
  exact ⟨r,m,g,rfl,.up (shift_edge e) l w⟩

theorem Inside.child (h : Inside p x) (e : Ray x y) (l : x ≤ p) :
    Inside p y := by
  obtain ⟨r,m,g,rfl,w⟩ := h
  exact ⟨r,m,g,rfl,.down (edge e) l w⟩

theorem anchor (h : Trapped r m) : Inside (r+m) m :=
  ⟨r,m,h,rfl,.stop⟩

theorem sibling (h : Trapped r m) (e : Ray r x) (l : 2*x ≤ r+m) :
    Root x := by
  have y : Inside (r+m) r :=
    ⟨r,m,h,rfl,.up (edge h.1.1.2.1) (by omega) .stop⟩
  exact (y.child e (by omega)).root l

variable {Y k : ℕ} {θ : ℝ} {S : Finset (ℕ × ℕ)}

def Slice (Y : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ a ∈ S, Inside a.1 a.2 ∧ 7*a.2 ≤ 6*a.1 ∧ a.2 ∈ Icc Y (12*Y)

theorem Slice.inj (s : Slice Y S) : Set.InjOn (Prod.snd : ℕ × ℕ → ℕ) (S : Set (ℕ × ℕ)) := by
  intro a u b v e
  have h := (s _ u).1
  rw [e] at h
  exact Prod.ext (h.unique (s _ v).1) e

theorem Slice.subset (s : Slice Y S) : S.image Prod.snd ⊆ thinPeaks Y := by
  intro x a
  obtain ⟨b,h,rfl⟩ := mem_image.mp a
  obtain ⟨i,l,v⟩ := s b h
  exact mem_filter.mpr ⟨v,i.outer l⟩

theorem Slice.card (s : Slice Y S) : S.card ≤ (thinPeaks Y).card := by
  rw [←card_image_of_injOn s.inj]
  exact card_le_card s.subset

theorem Slice.energy (s : Slice Y S) (a : PeakEnergy k Y θ) :
    (S.card:ℝ)^(2*k) ≤ (Code.energy k (S.image Prod.snd):ℝ)*(Y:ℝ)^θ := by
  rw [←card_image_of_injOn s.inj]
  exact a _ s.subset

theorem Slice.independent (s : Slice Y S) (a : PeakEnergy k Y θ)
    (u : Code.Separated k (S.image Prod.snd)) (d : 0 < k) :
    (S.card:ℝ)^k ≤ (k.factorial:ℝ)*(Y:ℝ)^θ := by
  rw [←card_image_of_injOn s.inj]
  exact TwinGate.independent a s.subset u d

end Xinghan.PrimeRows

