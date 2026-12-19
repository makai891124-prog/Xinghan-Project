import ForceTrack

namespace Xinghan.Force
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Flight Finset
open scoped Classical

variable {x y u v r p q s t m n k d h l : ℕ} {U V S T F : Finset ℕ}

variable {a b : ℕ}

noncomputable def tops (x a : ℕ) :=
  (Icc (x-2*a) (x-a)).filter (Plain x)
noncomputable def feet (y b : ℕ) :=
  (Icc (y+b) (y+2*b)).filter (fun v => Plain v y)

def HighSupply (x a l : ℕ) := 100*l ≤ (tops x a).card
def LowSupply (y b l : ℕ) := 100*l ≤ (feet y b).card

def spoiled (z : ℕ) (F : Finset ℕ) : Finset ℕ :=
  F ∪ F.image (fun w => w-z) ∪ F.image (fun w => z-w) ∪ F.image (fun w => z+w)

theorem damage (z : ℕ) (F : Finset ℕ) : (spoiled z F).card ≤ 4*F.card := by
  unfold spoiled
  refine (card_union_le _ _).trans (le_trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
      card_image_le)) card_image_le) ?_)
  omega

theorem survive (u : 100*l ≤ U.card) (k : F.card ≤ 21*l) (x : ℕ) :
    l ≤ (U \ spoiled x F).card := by
  have v : U.card ≤ (U \ spoiled x F).card + (spoiled x F).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro y t
    by_cases w : y ∈ spoiled x F
    · exact mem_union_right _ w
    exact mem_union_left _ (mem_sdiff.mpr ⟨t,w⟩)
  have := damage x F
  omega

theorem unhit (f : u ∉ spoiled x F) : u ∉ F :=
  fun z => f (by unfold spoiled; simp [z])

theorem upper_clean (f : u ∉ spoiled x F) (p : Plain x u) : Disjoint (labels x u) F := by
  apply disjoint_left.mpr
  intro z k d
  have := p.1
  have e := (mem_erase.mp k).2
  simp only [mem_insert,mem_singleton] at e
  apply f
  rcases e with h|h
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨z,d,by omega⟩)))
  exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨z,d,by omega⟩))

theorem lower_clean (f : v ∉ spoiled y F) (p : Plain v y) : Disjoint (labels v y) F := by
  apply disjoint_left.mpr
  intro z k d
  have := p.1
  have e := (mem_erase.mp k).2
  simp only [mem_insert,mem_singleton] at e
  apply f
  rcases e with h|h
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨z,d,by omega⟩)))
  exact mem_union_right _ (mem_image.mpr ⟨z,d,by omega⟩)

/-- The genuinely analytic middle, with both end sets and deleted
resources chosen after seeing the numbers. -/
def Channel (x y a b l : ℕ) : Prop :=
  ∀ U ⊆ tops x a, ∀ V ⊆ feet y b, l ≤ U.card → l ≤ V.card →
    ∀ F : Finset ℕ, F.card ≤ 21*l → ∃ u ∈ U, ∃ v ∈ V, ∃ n S,
      Track u v n (toll u v) S ∧ n+2 ≤ span u v ∧ Disjoint S F

def Good (x y : ℕ) (T : Finset ℕ) :=
  T.Nonempty ∧ ∃ n ≤ span x y, Track x y n (toll x y) T

theorem Good.small (e : Good x y S) : S.card ≤ 21 := by
  obtain ⟨_,n,d,k⟩ := e
  have := k.size
  unfold span at d
  split at d <;> omega

theorem wire (w : Channel x y a b l) (g : HighSupply x a l) (j : LowSupply y b l)
    (d : F.card ≤ 21*l) : ∃ T, Good x y T ∧ Disjoint T F := by
  obtain ⟨u,k,v,r,n,S,t,z,o⟩ := w
    _ sdiff_subset _ sdiff_subset (survive g d x) (survive j d y) _ d
  obtain ⟨h,f⟩ := mem_sdiff.mp k
  obtain ⟨i,e⟩ := mem_sdiff.mp r
  have p := (mem_filter.mp h).2
  have q := (mem_filter.mp i).2
  obtain ⟨s,c⟩ := align p q
  rw [s] at z
  rw [c] at t
  obtain ⟨W,bw,m⟩ := t.snoc q
  have a := Track.cons (as_ray p) bw
  rw [skip p,zero_add] at a
  have ne : (labels x u ∪ middle u y ∪ W).Nonempty := by
    have l := p.1
    exact ⟨x-u,mem_union_left _ (mem_union_left _ (mem_erase.mpr
      ⟨by omega,mem_insert_of_mem (mem_singleton_self _)⟩))⟩
  refine ⟨_,⟨ne,_,z,a⟩,?_⟩
  have j1 : Disjoint (middle u y) F := by
    unfold middle
    split <;> simp [unhit f]
  have j2 : Disjoint W F := by
    apply Disjoint.mono_left m
    exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨o,by simp [unhit e]⟩,lower_clean e q⟩
  exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨upper_clean f p,j1⟩,j2⟩

end Xinghan.Force

