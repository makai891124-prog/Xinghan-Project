import LateSeed
import LateSignal

namespace Xinghan.Late
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate PrimeRows Finset Filter
open scoped Classical

variable {p q r m x y z a b t N B H : ℕ} {c θ C : ℝ}

def SeedCut (c : ℝ) (p : ℕ) := ∀ x, SeedAt c x → 2*x < p

theorem SeedCut.mono (h : SeedCut c p) (d : p ≤ q) : SeedCut c q :=
  fun x k => (h x k).trans_le d

theorem seed_cut (h : LowInput c θ) (d : 0 ≤ θ) (g : θ < 1) (u : 0 < c) :
    ∃ p, SeedCut c p := by
  obtain ⟨N,k⟩ := finite_seeds h d g u
  exact ⟨2*N,fun x a => by have := k x a;omega⟩

theorem SeedAt.older (v : SeedAt c x) (u : 0 < c) (h : SeedCut c p) :
    ¬Fresh p x := by
  have d := h x v
  rintro ⟨b,n⟩
  rcases v with v|⟨a,_⟩
  · omega
  have no : children x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have e := cm.mp hy
    have := e.lt
    exact n (prior_iff.mpr ⟨y,.inl ((ray_iff b).mpr e),by omega⟩)
  have k := pc b
  rw [no,card_empty] at k
  apply a
  unfold shortage
  rw [show pairs (2*x)=0 by omega]
  have xp : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  simpa using mul_pos u (show (0:ℝ) < 2*x by positivity)

theorem waiting (u : 0 < c) (h : SeedCut c p)
    (z : x ≤ B) (n : ¬Arrived p B x) : Closed c x := by
  by_contra b
  obtain ⟨y,t,a⟩ := open_route b
  exact n ⟨y,subpath z t,a.older u h⟩

theorem whole (u : 0 < c) (h : SeedCut c p)
    (z : m ≤ B) (n : ¬Arrived p B m) (a : Link B m x) : Closed c x := by
  apply waiting u h _ (fun g => n (g.along a))
  by_cases t : x=m
  · omega
  exact a.symm.starts t

/-- Union over every threshold and remaining height. -/
def Waiting (p x : ℕ) : Prop :=
  ∃ q ≥ p, ∃ H ≥ x, ¬Arrived q H x

noncomputable def waiters (p B : ℕ) := (range (B+1)).filter (Waiting p)

theorem retained (u : 0 < c) (h : SeedCut c p) (v : Waiting p x) : Closed c x := by
  obtain ⟨_,l,_,s,n⟩ := v
  exact waiting u (h.mono l) s n

theorem wait_count (u : 0 < c) (h : SeedCut c p)
    (b : ∀ n : ℕ, 1 ≤ n →
      (((range (n+1)).filter (shortage c)).card:ℝ) ≤ C*(n:ℝ)^θ)
    (l : 1 ≤ B) : ((waiters p B).card:ℝ) ≤ C*(B:ℝ)^θ := by
  have s : waiters p B ⊆ (range (B+1)).filter (shortage c) := by
    intro y hy
    obtain ⟨d,k⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨d,(retained u h k).self.2⟩
  exact le_trans (by exact_mod_cast card_le_card s) (b B l)

theorem uniform (h : LowInput c θ) (d : 0 ≤ θ) (g : θ < 1) (u : 0 < c) :
    ∃ p, ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 1 ≤ B →
      ((waiters p B).card:ℝ) ≤ C*(B:ℝ)^θ := by
  obtain ⟨p,k⟩ := seed_cut h d g u
  obtain ⟨C,b,l⟩ := h
  exact ⟨p,C,b,fun _ z => wait_count u k l z⟩

theorem parent_union (n : ¬Arrived q B m) (l : p ≤ q)
    {U : Finset ℕ} (t : ∀ x ∈ U, Link B m x) :
    U.biUnion (parents B) ⊆ waiters p B := by
  intro r hr
  obtain ⟨x,k,h⟩ := mem_biUnion.mp hr
  obtain ⟨v,f⟩ := pm.mp h
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),
    q,l,B,v,fun g => n (g.along (.up f v (t _ k)))⟩

end Xinghan.Late

