import Surgery
/-!
Only the one-scale analytic estimates Expand and ManyParents are assumed.
The infinite propagation, the uniform exceptional set and the transfer to
the edited graph are discrete consequences.
-/
namespace Xinghan.Surgery
open PeakDescent CutRange HardCluster Finset Filter
open scoped Classical

def ClosedUp (P V : ℕ → Prop) := ∀ x y, Edge P x y → V y → V x
noncomputable def mass (V : ℕ → Prop) (X : ℕ) :=
  ((band X).filter V).card
def Enough (V : ℕ → Prop) (X a : ℕ) :=
  X ≤ mass V X * (Nat.log 2 X)^a

/-- Uniform estimate for the missing part of a large upper set, for a single
range of target scales. -/
def Expand (P : ℕ → Prop) :=
  ∀ a b : ℕ, ∀ᶠ X : ℕ in atTop, ∀ V : ℕ → Prop,
    ClosedUp P V → Enough V X a →
    ∀ Y, 64*X ≤ Y → Y < 4096*X →
      (failures V Y).card * (Nat.log 2 Y)^b < Y

/-- A separate one-edge estimate, on almost all lower vertices. -/
def ManyParents (P : ℕ → Prop) :=
  ∃ a : ℕ, 1 ≤ a ∧ Small (fun X =>
    (failures (fun y => Enough (fun r => Edge P r y) (4*X) a) X).card)

theorem count_all (V : ℕ → Prop) (X : ℕ) :
    mass V X + (failures V X).card = X := by
  unfold mass failures
  rw [card_filter_add_card_filter_not]
  simp [band]
  omega

theorem enough_of_few {V : ℕ → Prop} {X a : ℕ} (hx : 4 ≤ X) (ha : 1 ≤ a)
    (h : (failures V X).card * (Nat.log 2 X)^1 < X) : Enough V X a := by
  have hl : 2 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) hx
  have ht : 2 ≤ (Nat.log 2 X)^a := by
    exact le_trans hl (Nat.le_self_pow (by omega) _)
  rw [pow_one] at h
  have := Nat.mul_le_mul_left (failures V X).card hl
  have := count_all V X
  exact le_trans (by omega) (Nat.mul_le_mul_left (mass V X) ht)

theorem propagate {P : ℕ → Prop} (e : Expand P) (a : ℕ) (ha : 1 ≤ a) :
    ∀ᶠ X : ℕ in atTop, ∀ V, ClosedUp P V → Enough V X a → Typical V := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (e a 1)
  filter_upwards [eventually_ge_atTop (N+4)] with X hx
  intro V c seed
  have more (Y : ℕ) (hy : 64*X ≤ Y) : Enough V Y a := by
    induction Y using Nat.strong_induction_on with
    | ind Y ih =>
      apply enough_of_few (by omega) ha
      by_cases h : Y < 4096*X
      · exact hN X (by omega) V c seed Y hy h
      · exact hN (Y/64) (by omega) V c (ih _ (by omega) (by omega))
          Y (by omega) (by omega)
  intro b
  obtain ⟨M,hM⟩ := eventually_atTop.1 (e a b)
  filter_upwards [eventually_ge_atTop (4096*X+64*M)] with Y hy
  exact hM (Y/64) (by omega) V c (more _ (by omega)) Y (by omega) (by omega)

def Basin (P : ℕ → Prop) (y x : ℕ) := Drop P x y
def Live (P : ℕ → Prop) (y : ℕ) := Typical (Basin P y)

theorem close_basin (P : ℕ → Prop) (y : ℕ) : ClosedUp P (Basin P y) :=
  fun _ _ e d => Drop.step e d

private theorem fail_mem {V : ℕ → Prop} {x X : ℕ} :
    x ∈ failures V X ↔ x ∈ band X ∧ ¬V x := mem_filter

theorem mono_typ {V W : ℕ → Prop} (h : Typical V) (g : ∀ x, V x → W x) :
    Typical W := by
  refine Small.mono h fun X => card_le_card ?_
  intro x hx
  obtain ⟨m,n⟩ := fail_mem.mp hx
  exact fail_mem.mpr ⟨m,fun v => n (g x v)⟩

theorem append_drop {P : ℕ → Prop} {r x y : ℕ} (d : Drop P x r)
    (e : Edge P r y) : Drop P x y := by
  induction d with
  | stop => exact .step e (.stop _)
  | step g _ ih => exact .step g (ih e)

theorem transfer_drop {P Q : ℕ → Prop} {r x : ℕ} (sub : ∀ n, P n → Q n)
    (d : Drop P x r) : Drop Q x r := by
  induction d with
  | stop => exact .stop _
  | step g _ ih =>
    refine .step ?_ ih
    rcases g with u|⟨u,v,z⟩
    · exact .inl u
    · exact .inr ⟨u,sub _ v,sub _ z⟩

theorem bad_up (P : ℕ → Prop) : ClosedUp P (fun x => ¬Live P x) := by
  intro r y e n h
  apply n
  refine mono_typ h fun x d => ?_
  exact append_drop d e

theorem good_typical {P : ℕ → Prop} (e : Expand P) (p : ManyParents P) :
    Typical (Live P) := by
  obtain ⟨a,ha,thin⟩ := p
  obtain ⟨N,hN⟩ := eventually_atTop.1 (propagate e a ha)
  intro b
  filter_upwards [thin b,eventually_ge_atTop N] with X hx hx'
  apply lt_of_le_of_lt _ hx
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro y hy
  obtain ⟨m,n⟩ := fail_mem.mp hy
  refine fail_mem.mpr ⟨m,fun seed => n ?_⟩
  apply hN (4*X) (by omega) _ (close_basin P y)
  apply le_trans seed
  apply Nat.mul_le_mul_right
  unfold mass
  apply card_le_card
  intro r hr
  obtain ⟨u,v⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨u,Drop.step v (.stop _)⟩

theorem dichotomy {P V : ℕ → Prop} (e : Expand P) (c : ClosedUp P V)
    (h : ¬ Typical V) : Small (mass V) := by
  intro a
  filter_upwards [propagate e (a+1) (by omega),eventually_ge_atTop (2:ℕ)] with X hx hx'
  have hl : 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) hx'
  by_contra! hn
  apply h
  apply hx V c
  unfold Enough
  rw [pow_succ, ← mul_assoc]
  exact hn.trans (Nat.le_mul_of_pos_right _ hl)

theorem Plan.anchor_live (s : Plan) {P : ℕ → Prop}
    (sub : ∀ n, P n → s.patch n) (live : Live P s.w) :
    Live s.patch s.m := by
  refine mono_typ live fun x d => ?_
  exact append_drop (transfer_drop sub d) (.inr s.to_anchor)

theorem odd_live {P : ℕ → Prop} (typ : Typical (Live P)) (M : ℕ) :
    ∃ w, M < w ∧ w % 2 = 1 ∧ Live P w := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (typ 1)
  let n := N + M + 2
  have hn : M < 2*n ∧ 4 ≤ 2*n ∧ N ≤ 2*n := by dsimp [n]; omega
  have e := hN (2*n) hn.2.2
  change (failures (Live P) (2*n)).card * (Nat.log 2 (2*n)) ^ 1 < 2*n at e
  rw [pow_one] at e
  have hlog : 2 ≤ Nat.log 2 (2*n) := Nat.le_log_of_pow_le (by decide) hn.2.1
  by_contra! h
  have hcard : n ≤ (failures (Live P) (2*n)).card := by
    apply le_trans (show n ≤ (range n).card by simp)
    apply card_le_card_of_injOn (fun i : ℕ => 2*n+2*i+1)
    · intro i hi
      have li : i < n := mem_range.mp hi
      change 2*n+2*i+1 ∈ failures (Live P) (2*n)
      exact fail_mem.mpr ⟨mem_Ico.mpr (by omega),h _ (by omega) (by omega)⟩
    · intro i _ j _ eq
      simp only at eq
      omega
  have := Nat.mul_le_mul hcard hlog
  omega

def trimmed (m p : ℕ) := p.Prime ∧ (p < m ∨ 2*m-1 ≤ p)

theorem edited {K m : ℕ} (hk : 5 ≤ K) (hg : 2*K + 4 < m) (he : m % 2 = 0)
    (check : ∀ n, 2 < n → n ≤ K+1 → ∃ y, Ray n y)
    (typ : Typical (ForkScale.Low 2)) (e : Expand (trimmed m))
    (p : ManyParents (trimmed m)) :
    ∃ P : ℕ → Prop, (∀ q ≤ K, P q ↔ q.Prime) ∧
      Typical (fun q => P q ↔ q.Prime) ∧ (∀ n, Access P n) ∧
      (∀ y, ¬ Edge P m y) ∧ (∀ n, 0 < n → n ≠ m → ∃ y, Edge P n y) ∧
      ¬Join P (m+3) ∧ Live P m := by
  obtain ⟨w,hw,ho,l⟩ := odd_live (good_typical e p) (4*m)
  let s : Plan := ⟨K,m,w,hk,hg,he,hw,ho,check⟩
  refine ⟨s.patch,fun _ h => s.prefix_ok h,s.thin_patch typ,s.connected,s.no_edge,
    fun _ h i => s.ordinary h i,s.conflict,s.anchor_live ?_ l⟩
  rintro q ⟨a,b|b⟩
  · exact .inl (.inl ⟨b,.inl a⟩)
  · exact .inl (.inr ⟨b,.inl a⟩)

end Xinghan.Surgery
