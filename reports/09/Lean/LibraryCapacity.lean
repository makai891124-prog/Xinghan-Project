import LibraryReverse

/-! Exact capacities for ordered products X^k Y^(n-k), for any nonempty
set of counts with extremes l,h. No assumption on interior support. -/

open Fourth Sixth.Response Seventh.Turn Eighth.Reserve
noncomputable section
namespace Ninth.Library

variable {A B D : Op}


variable {X Y : Op} {S : Set ℕ} {l h n : ℕ}

structure Factors (X Y : Op) where
  d : Op
  a : Op
  b : Op
  positive : 0 < count d
  small : 0 < count b
  order : count b ≤ count a
  da : Commute d a
  db : Commute d b
  ab : Commute a b
  cop : Cop a b
  plus_eq : X = d * a
  minus_eq : Y = d * b

def Early (X Y : Op) (n : ℕ) (S : Set ℕ) (K : ℕ) : Prop :=
  ∃ (e : Site → Fin K) (f : ℕ → Fin K → Site),
    ∀ x k, k ∈ S → x - f k (e x) ∈ (X^k * Y^(n-k)).range

def Late (X Y : Op) (n : ℕ) (S : Set ℕ) (K : ℕ) : Prop :=
  ∃ f : Fin K → Site, ∀ k, k ∈ S → ∀ x, ∃ i, x - f i ∈ (X^k * Y^(n-k)).range

def Joint (F : Factors X Y) (n l h : ℕ) : Op := F.d ^ n * (F.a^h * F.b^(n-l))

theorem factors_apply (F : Factors X Y) {k : ℕ} (hk : k ≤ n) :
    X^k * Y^(n-k) = F.d ^ n * (F.a ^ k * F.b ^ (n-k)) := by
  conv_lhs => lhs; rw [F.plus_eq]
  conv_lhs => rhs; rw [F.minus_eq]
  rw [F.da.mul_pow,F.db.mul_pow,mul_assoc,
    ← mul_assoc (F.a^k), ((F.da.pow_left (n-k)).pow_right k).symm.eq,
    mul_assoc (F.d^(n-k)),← mul_assoc,← pow_add,Nat.add_sub_of_le hk]

theorem range_product (F : Factors X Y) (i j : ℕ) :
    (F.a^i * F.b^j).range = (F.a^i).range ⊓ (F.b^j).range :=
  cop_inf (by rw [count_power]; exact pow_pos (F.small.trans_le F.order) _)
    (by rw [count_power]; exact pow_pos F.small _)
    ((F.ab.pow_left i).pow_right j) (cop_powers F.ab F.cop i j)

theorem all_iff_joint (F : Factors X Y) (hl : IsLeast S l) (hh : IsGreatest S h)
    (hn : h ≤ n) (x : Site) :
    (∀ k, k ∈ S → x ∈ (X^k * Y^(n-k)).range) ↔ x ∈ (Joint F n l h).range := by
  constructor
  · intro H
    have Hh := H h hh.1
    have Hl := H l hl.1
    rw [factors_apply F hn] at Hh
    rw [factors_apply F ((hh.2 hl.1).trans hn)] at Hl
    obtain ⟨u,rfl⟩ := Hh
    obtain ⟨v,hv⟩ := Hl
    let z := (F.a^h * F.b^(n-h)) u
    have hz : z ∈ (F.a^h * F.b^(n-h)).range := ⟨u,rfl⟩
    have ht : z ∈ (F.a^l * F.b^(n-l)).range :=
      ⟨v,count_injective (A := F.d^n) (by rw [count_power]; exact pow_pos F.positive _) hv⟩
    rw [range_product] at hz ht
    have hw : z ∈ (F.a^h * F.b^(n-l)).range := by
      rw [range_product]
      exact ⟨hz.1,ht.2⟩
    obtain ⟨w,hw⟩ := hw
    exact ⟨w,congrArg (F.d^n) hw⟩
  · rintro ⟨u,rfl⟩ k hk
    rw [factors_apply F ((hh.2 hk).trans hn)]
    have hz : (F.a^h * F.b^(n-l)) u ∈ (F.a^h * F.b^(n-l)).range := ⟨u,rfl⟩
    rw [range_product F h (n-l)] at hz
    have hw : (F.a^h * F.b^(n-l)) u ∈ (F.a^k * F.b^(n-k)).range := by
      rw [range_product]
      exact ⟨power_le _ (hh.2 hk) hz.1, power_le _ (Nat.sub_le_sub_left (hl.2 hk) n) hz.2⟩
    obtain ⟨v,hv⟩ := hw
    exact ⟨v,congrArg (F.d^n) hv⟩

theorem joint_count (F : Factors X Y) (n l h : ℕ) :
    count (Joint F n l h) = count F.d ^ n * (count F.a ^ h * count F.b ^ (n-l)) := by
  simp only [Joint,count_comp,count_power]

theorem early_capacity (F : Factors X Y) (hl : IsLeast S l) (hh : IsGreatest S h)
    (hn : h ≤ n) (K : ℕ) :
    Early X Y n S K ↔ count F.d ^ n * (count F.a ^ h * count F.b ^ (n-l)) ≤ K := by
  classical
  have hj : 0 < count (Joint F n l h) := by
    rw [joint_count]
    exact Nat.mul_pos (pow_pos F.positive _)
      (Nat.mul_pos (pow_pos (F.small.trans_le F.order) _) (pow_pos F.small _))
  rw [← joint_count,← cover_iff hj K]
  constructor
  · rintro ⟨e,f,hf⟩
    have hit (i : Fin K) : ∃ y, (∃ x, e x = i) → e y = i := by
      by_cases h' : ∃ x, e x = i
      · obtain ⟨x,hx⟩ := h'
        exact ⟨x,fun _ => hx⟩
      · exact ⟨0,fun hi => (h' hi).elim⟩
    choose c hc using hit
    refine ⟨c,fun x => ⟨e x,(all_iff_joint F hl hh hn _).mp ?_⟩⟩
    intro k hk
    have ht := hf (c (e x)) k hk
    rw [hc _ ⟨x,rfl⟩] at ht
    simpa using (X^k * Y^(n-k)).range.sub_mem (hf x k hk) ht
  · rintro ⟨a,ha⟩
    choose e he using ha
    exact ⟨e,fun _ => a,fun x => (all_iff_joint F hl hh hn _).mpr (he x)⟩

theorem late_capacity (F : Factors X Y) (hh : IsGreatest S h) (hn : h ≤ n) (K : ℕ) :
    Late X Y n S K ↔ count X ^ h * count Y ^ (n-h) ≤ K := by
  constructor
  · rintro ⟨f,hf⟩
    have hp : 0 < count (X^h * Y^(n-h)) := by
      rw [factors_apply F hn,count_comp,count_comp,count_power,count_power,count_power]
      exact Nat.mul_pos (pow_pos F.positive _)
        (Nat.mul_pos (pow_pos (F.small.trans_le F.order) _) (pow_pos F.small _))
    have hK := (cover_iff hp K).mp ⟨f,hf h hh.1⟩
    simpa only [count_comp,count_power] using hK
  · intro hK
    have hd : 0 < count (F.d^n * F.b^(n-h)) := by
      rw [count_comp,count_power,count_power]
      exact Nat.mul_pos (pow_pos F.positive _) (pow_pos F.small _)
    have ht : count (F.d^n * F.b^(n-h)) * count F.a ^ h ≤ K := by
      rw [← count_power,← count_power,← count_comp,factors_apply F hn] at hK
      simp only [count_comp,count_power] at *
      rwa [mul_right_comm,mul_assoc]
    obtain ⟨f,hf⟩ := prefixed_reps F.ab F.cop F.small F.order hd h K ht
    refine ⟨f,?_⟩
    intro k hk
    have kh : k ≤ h := hh.2 hk
    have ht' : X^k * Y^(n-k) =
        (F.d^n * F.b^(n-h)) * (F.a^k * F.b^(h-k)) := by
      rw [factors_apply F (kh.trans hn),mul_assoc (F.d^n),← mul_assoc (F.b^(n-h)),
        ((F.ab.pow_left k).pow_right (n-h)).symm.eq,mul_assoc (F.a^k),
        ← pow_add,show n - h + (h - k) = n - k by omega]
    rw [ht']
    exact hf k (h-k) (Nat.add_sub_of_le kh)

end Ninth.Library
