import ForkScale

/-!
Connectivity does not imply local joining in graphs of the same sum/difference
form, even if the prime predicate is retained on a prescribed checked prefix.
This is a model result. It is not a counterexample about Nat.Prime.
-/
namespace Xinghan.Surgery
open PeakDescent ForkScale CutRange HardCluster Finset Filter
open scoped Classical

def Pair (P : ℕ → Prop) (r y : ℕ) : Prop :=
  y + 3 ≤ r ∧ P (r+y) ∧ P (r-y)

def Edge (P : ℕ → Prop) (r y : ℕ) : Prop :=
  (0 < r ∧ r ≤ 2 ∧ y = 0) ∨ Pair P r y

inductive Access (P : ℕ → Prop) : ℕ → Prop
  | zero : Access P 0
  | down {r y} : Edge P r y → Access P y → Access P r
  | up {r y} : Edge P r y → Access P r → Access P y

inductive Drop (P : ℕ → Prop) : ℕ → ℕ → Prop
  | stop (r) : Drop P r r
  | step {r y z} : Edge P r y → Drop P y z → Drop P r z

def Join (P : ℕ → Prop) (r : ℕ) :=
  ∀ u v, Edge P r u → Edge P r v → ∃ z, Drop P u z ∧ Drop P v z

theorem le_drop {P : ℕ → Prop} {r z : ℕ} (d : Drop P r z) : z ≤ r := by
  induction d with
  | stop => exact le_rfl
  | step e _ ih => unfold Edge Pair at e; omega

structure Plan where
  K : ℕ
  m : ℕ
  w : ℕ
  prefix5 : 5 ≤ K
  gap : 2*K + 4 < m
  even : m % 2 = 0
  anchor : 4*m < w
  odd : w % 2 = 1
  checked : ∀ n, 2 < n → n ≤ K+1 → ∃ y, Ray n y

namespace Plan
variable (s : Plan)

/-- No admitted integer lies in [m,2m-2]. The two anchor entries are optional
for connectivity and permit a prescribed typical source w. -/
def base (p : ℕ) : Prop :=
  (p < s.m ∧ (p.Prime ∨ (s.K < p ∧ p % 2 = 1))) ∨
  (2*s.m-1 ≤ p ∧ (p.Prime ∨ p = 2*s.m+1 ∨ p = 2*s.m+3 ∨
                  p = s.w+s.m ∨ p = s.w-s.m))

def miss (n : ℕ) : Prop := s.m < n ∧ ¬∃ y, Pair s.base n y
def patch (p : ℕ) : Prop := s.base p ∨ ∃ n, s.miss n ∧ p = 2*n-3

theorem prefix_ok {p : ℕ} (h : p ≤ s.K) : s.patch p ↔ p.Prime := by
  have := s.gap
  constructor
  · rintro (g|⟨n,⟨hn,_⟩,e⟩)
    · unfold base at g
      rcases g with (⟨_,u|u⟩|u)
      · exact u
      · omega
      · omega
    · omega
  · exact fun hp => .inl (.inl ⟨by omega,.inl hp⟩)

theorem above {p : ℕ} (h : 2*s.m-1 ≤ p) (e : p.Prime) : s.base p :=
  .inr ⟨h,.inl e⟩

theorem no_edge (y : ℕ) : ¬ Edge s.patch s.m y := by
  have := s.gap
  rintro (g|⟨h,g,_⟩)
  · omega
  rcases g with ((u|u)|⟨n,⟨hn,_⟩,e⟩) <;> omega

theorem below {n : ℕ} (hn : 2 < n) (h : n < s.m) : ∃ y, Pair s.patch n y := by
  have := s.gap
  by_cases g : n ≤ s.K+1
  · obtain ⟨y,a,b,c⟩ := s.checked n hn g
    exact ⟨y,a,.inl (.inl ⟨by omega,.inl b⟩),.inl (.inl ⟨by omega,.inl c⟩)⟩
  by_cases t : n % 2 = 1
  · exact ⟨0,by omega,.inl (.inl ⟨by omega,.inr ⟨by omega,by omega⟩⟩),
      .inl (.inl ⟨by omega,.inr ⟨by omega,by omega⟩⟩)⟩
  have := s.even
  have := s.prefix5
  exact ⟨1,by omega,.inl (.inl ⟨by omega,.inr ⟨by omega,by omega⟩⟩),
    .inl (.inl ⟨by omega,.inr ⟨by omega,by omega⟩⟩)⟩

theorem ordinary {n : ℕ} (h : 0 < n) (g : n ≠ s.m) : ∃ y, Edge s.patch n y := by
  by_cases e : n ≤ 2
  · exact ⟨0,.inl ⟨h,e,rfl⟩⟩
  rcases lt_or_gt_of_ne g with u|u
  · obtain ⟨y,f⟩ := s.below (by omega) u
    exact ⟨y,.inr f⟩
  by_cases b : ∃ y, Pair s.base n y
  · obtain ⟨y,a,c,d⟩ := b
    exact ⟨y,.inr ⟨a,.inl c,.inl d⟩⟩
  refine ⟨n-3,.inr ⟨by omega,.inr ⟨n,⟨u,b⟩,by omega⟩,?_⟩⟩
  rw [show n-(n-3)=3 by omega]
  exact (s.prefix_ok (le_trans (by decide) s.prefix5)).mpr (by decide)

theorem apex : Edge s.patch (s.m+3) s.m ∧ Edge s.patch (s.m+3) (s.m-2) := by
  have := s.gap
  have hp := s.prefix5
  constructor
  · refine .inr ⟨by omega,.inl (.inr ⟨by omega,.inr (.inr (.inl (by omega)))⟩),?_⟩
    rw [show s.m+3-s.m=3 by omega]
    exact (s.prefix_ok (by omega)).mpr (by decide)
  · refine .inr ⟨by omega,.inl (.inr ⟨by omega,.inr (.inl (by omega))⟩),?_⟩
    rw [show s.m+3-(s.m-2)=5 by omega]
    exact (s.prefix_ok hp).mpr (by decide)

theorem to_anchor : Pair s.patch s.w s.m := by
  have := s.anchor
  have := s.gap
  exact ⟨by omega,.inl (.inr ⟨by omega,.inr (.inr (.inr (.inl rfl)))⟩),
    .inl (.inr ⟨by omega,.inr (.inr (.inr (.inr rfl)))⟩)⟩

theorem connected (n : ℕ) : Access s.patch n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · rw [hz]; exact .zero
    by_cases hm : n = s.m
    · have := s.gap
      rw [hm]
      exact .up s.apex.1 (.down s.apex.2 (ih _ (by omega)))
    obtain ⟨y,e⟩ := s.ordinary (by omega) hm
    exact .down e (ih y (by unfold Edge Pair at e; omega))

theorem conflict : ¬Join s.patch (s.m+3) := by
  intro g
  obtain ⟨z,u,v⟩ := g _ _ s.apex.1 s.apex.2
  cases u with
  | stop => have := s.gap; have := le_drop v; omega
  | step e _ => exact s.no_edge _ e

theorem thin_miss (typ : Typical (Low 2)) :
    Small (fun X => ((band X).filter s.miss).card) := by
  intro a
  filter_upwards [typ a,eventually_ge_atTop (4*s.m)] with X hx ht
  apply lt_of_le_of_lt _ hx
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro n hn
  obtain ⟨b,_,e⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨b,?_⟩
  obtain ⟨lo,_⟩ := mem_Ico.mp b
  rintro ⟨y,⟨u,v,w⟩,_,g⟩
  exact e ⟨y,u,s.above (by omega) v,s.above (by omega) w⟩

theorem small_half {f : ℕ → ℕ} (h : Small f) :
    Small (fun X => f ((X+1)/2)) := by
  intro a
  obtain ⟨N,hN⟩ := eventually_atTop.1 (small_mul h (2^a) a)
  filter_upwards [eventually_ge_atTop (2*N+4)] with X hx
  let Y := (X+1)/2
  have hl : 1 ≤ Nat.log 2 Y := Nat.le_log_of_pow_le (by decide) (by dsimp [Y]; omega)
  have hlog := Nat.log_mono_right (b:=2) (show X ≤ Y*2 by dsimp [Y]; omega)
  rw [Nat.log_mul_base (by decide) (by dsimp [Y]; omega)] at hlog
  have e := hN Y (by dsimp [Y]; omega)
  unfold weight at e
  have q := Nat.mul_le_mul_left (f Y)
    (Nat.pow_le_pow_left (show Nat.log 2 X ≤ 2*Nat.log 2 Y by omega) a)
  rw [mul_pow, mul_left_comm] at q
  exact lt_of_lt_of_le (lt_of_le_of_lt q e) (by dsimp [Y]; omega)

private theorem failed {P : ℕ → Prop} {X p : ℕ} (h : p ∈ failures P X) :
    p ∈ band X ∧ ¬ P p := mem_filter.mp h

theorem thin_patch (typ : Typical (Low 2)) :
    Typical (fun p => s.patch p ↔ p.Prime) := by
  let S := fun X => (band X).filter s.miss
  have h0 : Small (fun X => (S X).card) := s.thin_miss typ
  intro a
  filter_upwards [(Small.add (small_half h0) h0) a,
    eventually_ge_atTop (2*s.w+2*s.m+10)] with X hx ht
  apply lt_of_le_of_lt _ hx
  apply Nat.mul_le_mul_right
  apply le_trans _ (card_union_le (S ((X+1)/2)) (S X))
  apply le_trans _ (card_image_le (f := fun n : ℕ => 2*n-3))
  apply card_le_card
  intro p hp
  obtain ⟨b,e⟩ := failed hp
  obtain ⟨lo,hi⟩ := mem_Ico.mp b
  by_cases g : s.patch p
  · rcases g with ((u|⟨_,v|v⟩)|⟨n,m,k⟩)
    · omega
    · exact (e ⟨fun _ => v,fun _ => .inl (s.above (by omega) v)⟩).elim
    · omega
    · refine mem_image.mpr ⟨n,mem_union.mpr ?_,k.symm⟩
      by_cases t : n < X
      · exact .inl (mem_filter.mpr ⟨mem_Ico.mpr (by omega),m⟩)
      · exact .inr (mem_filter.mpr ⟨mem_Ico.mpr (by omega),m⟩)
  · exact (e ⟨fun x => (g x).elim,fun v => .inl (s.above (by omega) v)⟩).elim

end Plan
end Xinghan.Surgery
