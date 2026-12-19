import LabelBridge
namespace Xinghan.StarBirth
open PrimeStep PeakDescent Orbit Absorb Relay Finset
open scoped Classical
set_option maxHeartbeats 1500000
variable {x y z u v a b i j q p d r t s m n k B D : ℕ}
variable {A U V T : Finset ℕ}


/-- A main theorem failure in a smaller menu can be a false alarm even
    if any finite set of displacements can be used. -/
def MissMenu (A : Finset ℕ) (x : ℕ) : Prop :=
  ∃ r, r ≤ 6*x ∧ FirstRay r x ∧ (∀ T, ¬Armed r x A T) ∧
       (∀ T, Covers r T → Tests r x T)

theorem menu_count
    (h : ∀ x ∈ U, ∀ a ∈ A, ¬(2*x-a).Prime)
    (f : ∀ x ∈ U, x ∉ V → Live x) :
    U.card ≤ (U.filter (MissMenu A)).card + V.card := by
  have g : U \ V ⊆ U.filter (MissMenu A) := by
    intro x i
    obtain ⟨u,v⟩ := mem_sdiff.mp i
    exact mem_filter.mpr ⟨u,blocked (f _ u v) (h _ u)⟩
  have j := card_le_card g
  have := le_card_sdiff V U
  omega

theorem multi_blocks (U V A : Finset ℕ) (M H : ℕ) (base : ℕ → ℕ)
    (span : ∀ i < M, ∀ j < H, base i+j ∈ U)
    (free : ∀ i < M, ∀ j < H, ∀ a ∈ A, ¬(2*(base i+j)-a).Prime)
    (dis : ∀ i k, i < k → k < M → base i+H ≤ base k)
    (good : ∀ x ∈ U, x ∉ V → Live x) :
    ∃ B ⊆ range M, M ≤ B.card + V.card ∧
      ∀ i ∈ B, ∀ j < H, base i+j ∈ U ∧ MissMenu A (base i+j) := by
  let bad := fun i => ∃ j < H, base i+j ∈ V
  let W := (range M).filter bad
  have e : ∀ i ∈ W, ∃ j < H, base i+j ∈ V := fun i h => (mem_filter.mp h).2
  choose! j l h using e
  have u : W.card ≤ V.card := by
    refine card_le_card_of_injOn (fun i => base i+j i) ?_ ?_
    · exact fun i g => h i g
    intro i gi k gk z
    have is := mem_range.mp (mem_filter.mp gi).1
    have ks := mem_range.mp (mem_filter.mp gk).1
    have := l i gi
    have := l k gk
    change base i+j i = base k+j k at z
    rcases lt_trichotomy i k with a|a|a
    · have := dis i k a ks
      omega
    · exact a
    · have := dis k i a is
      omega
  refine ⟨range M \ W,sdiff_subset,?_,?_⟩
  · have a := le_card_sdiff W (range M)
    rw [card_range] at a
    omega
  intro i gi k lk
  obtain ⟨iM,g⟩ := mem_sdiff.mp gi
  have n := mem_range.mp iM
  have v := span i n k lk
  have p : base i+k ∉ V := fun a => g (mem_filter.mpr ⟨iM,⟨k,lk,a⟩⟩)
  exact ⟨v,blocked (good _ v p) (free i n k lk)⟩

theorem miss_cover (u : B ≤ r) (v : r ≤ 2*B) (g : 3 ≤ B)
    (h : ∀ d ∈ T, ¬(2*r-3+2*d).Prime) :
    ∃ z, B ≤ z ∧ z ≤ 2*B ∧ ¬Covers z T := by
  refine ⟨r,u,v,fun j => ?_⟩
  obtain ⟨d,i,e⟩ := j 3 le_rfl (by omega) Nat.prime_three
  exact h d i (by rwa [show 2*r-3+2*d = 2*(r+d)-3 by omega])

theorem true_cluster (k : ℕ) (P : ℕ) (g : P.Prime) (h : 10 ≤ P) (z : 3*k ≤ P)
    (gap : ∀ n, n < P → P ≤ n+k → ¬n.Prime)
    (S Q : Finset ℕ)
    (cost : ∀ a ∈ A, ∀ q ∈ Q, a+q ≤ k)
    (pr : ∀ q ∈ Q, q.Prime ∧ 3 ≤ q ∧ q ≤ k)
    (ok : ∀ q ∈ Q, (P-q)/2 ∉ S → Split ((P-q)/2)) :
    ∃ F ⊆ Q, Q.card ≤ F.card+S.card ∧
      ∀ q ∈ F, MissMenu A ((P-q)/2) ∧ FirstRay ((P-q)/2+q) ((P-q)/2) := by
  have j : ∀ q ∈ Q, P=2*((P-q)/2)+q := by
    intro q t
    obtain ⟨v,d,u⟩ := pr q t
    have := v.eq_two_or_odd
    have := g.eq_two_or_odd
    omega
  let W := Q.filter (fun q => (P-q)/2 ∈ S)
  have u : W.card ≤ S.card := by
    refine card_le_card_of_injOn (fun q => (P-q)/2) ?_ ?_
    · exact fun i t => (mem_filter.mp t).2
    intro i gi b gb e
    have := j i (mem_filter.mp gi).1
    have := j b (mem_filter.mp gb).1
    change (P-i)/2 = (P-b)/2 at e
    omega
  refine ⟨Q \ W,sdiff_subset,?_,?_⟩
  · have := le_card_sdiff W Q
    omega
  intro q zq
  obtain ⟨t,d⟩ := mem_sdiff.mp zq
  have sp := ok _ t (fun m => d (mem_filter.mpr ⟨t,m⟩))
  obtain ⟨v,w,b⟩ := pr q t
  obtain ⟨a,e⟩ := gap_family_force P g h (j q t) v w (by omega) gap b
  exact ⟨⟨_,by omega,a,e _ (fun _ f => cost _ f _ t),fun T m => (ready a m).mpr sp⟩,a⟩
end Xinghan.StarBirth

