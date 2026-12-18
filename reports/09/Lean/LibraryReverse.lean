import LibraryBasic

/-! Reverse reuse as an inductive construction on actual integer operators.
One address appends a high digit on the A-side and prepends a low digit on
the B-side. All branches share the same paired list. -/

open Fourth Sixth.Response Seventh.Turn Eighth.Reserve
noncomputable section
namespace Ninth.Library

variable {A B D : Op}


def PairCover {K : ℕ} (A B : Op) (n : ℕ) (f g : Fin K → Site) : Prop :=
  ∀ i j : ℕ, i+j=n → ∀ x y : Site, ∃ k, x - f k ∈ (A^i).range ∧ y - g k ∈ (B^j).range

theorem reverse_cover (hb : 0 < count B) (hba : count B ≤ count A) (n : ℕ) :
    ∃ f g : Fin (count A ^ n) → Site, PairCover A B n f g := by
  obtain ⟨a,ha⟩ := (cover_iff (hb.trans_le hba) _).mpr le_rfl
  obtain ⟨b,hb'⟩ := (cover_iff hb _).mpr hba
  induction n with
  | zero =>
    rw [pow_zero]
    refine ⟨fun _ => 0,fun _ => 0,?_⟩
    intro i j hij x y
    rw [show i = 0 by omega, show j = 0 by omega,pow_zero,pow_zero]
    exact ⟨0,⟨x,by simp; rfl⟩,⟨y,by simp; rfl⟩⟩
  | succ n ih =>
    obtain ⟨f,g,hfg⟩ := ih
    rw [pow_succ]
    let e : Fin (count A ^ n) × Fin (count A) ≃ Fin (count A ^ n * count A) := finProdFinEquiv
    refine ⟨fun t => f (e.symm t).1 + (A^n) (a (e.symm t).2),
      fun t => b (e.symm t).2 + B (g (e.symm t).1),?_⟩
    intro i j hij x y
    cases j with
    | zero =>
      obtain ⟨k,⟨v,hv⟩,_⟩ := hfg n 0 rfl x y
      obtain ⟨r,w,hw⟩ := ha v
      refine ⟨e (k,r),?_⟩
      simp only [Equiv.symm_apply_apply]
      rw [show i = n+1 by omega, pow_zero,pow_succ]
      refine ⟨⟨w,?_⟩,⟨_,rfl⟩⟩
      change (A^n) (A w) = _
      change A w = v - a r at hw
      change (A^n) v = x - f k at hv
      rw [hw,map_sub,hv]
      abel
    | succ j =>
      obtain ⟨r,v,hv⟩ := hb' y
      obtain ⟨k,hk,⟨w,hw⟩⟩ := hfg i j (by omega) x v
      refine ⟨e (k,r),?_⟩
      simp only [Equiv.symm_apply_apply]
      constructor
      · rw [← sub_sub]
        exact (A^i).range.sub_mem hk
          (power_le A (show i ≤ n by omega) (show (A^n) (a r) ∈ (A^n).range from ⟨_,rfl⟩))
      · rw [pow_succ']
        refine ⟨w,?_⟩
        change B ((B^j) w) = _
        change (B^j) w = v - g k at hw
        change B v = y - b r at hv
        rw [hw,map_sub,hv]
        abel

theorem common_reps (e : Commute A B) (h : Cop A B)
    (hb : 0 < count B) (hba : count B ≤ count A) (n : ℕ) :
    ∃ f : Fin (count A ^ n) → Site,
      ∀ i j : ℕ, i+j=n → ∀ x : Site, ∃ k, x - f k ∈ (A^i * B^j).range := by
  obtain ⟨a,b,hab⟩ := reverse_cover hb hba n
  choose z hz hz' using fun k => crt (cop_powers e h n n) (a k) (b k)
  refine ⟨z,?_⟩
  intro i j hij x
  obtain ⟨k,hk,hl⟩ := hab i j hij x x
  have ai : 0 < count (A^i) := by rw [count_power]; exact pow_pos (hb.trans_le hba) _
  have bj : 0 < count (B^j) := by rw [count_power]; exact pow_pos hb _
  refine ⟨k,?_⟩
  rw [cop_inf ai bj ((e.pow_left i).pow_right j) (cop_powers e h i j)]
  constructor
  · simpa using (A^i).range.add_mem hk (power_le A (show i ≤ n by omega) (hz k))
  · simpa using (B^j).range.add_mem hl (power_le B (show j ≤ n by omega) (hz' k))

theorem prefixed_reps (e : Commute A B) (h : Cop A B)
    (hb : 0 < count B) (hba : count B ≤ count A) (hd : 0 < count D)
    (n K : ℕ) (hk : count D * count A ^ n ≤ K) :
    ∃ f : Fin K → Site, ∀ i j : ℕ, i+j=n → ∀ x, ∃ k, x - f k ∈ (D * (A^i * B^j)).range := by
  obtain ⟨a,ha⟩ := (cover_iff hd _).mpr le_rfl
  obtain ⟨b,hb'⟩ := common_reps e h hb hba n
  let T := Fin (count D) × Fin (count A ^ n)
  let t : T ↪ Fin K := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hk)
  let : Nonempty T := ⟨⟨⟨0,hd⟩,⟨0,pow_pos (hb.trans_le hba) _⟩⟩⟩
  let s := Function.invFun t
  have st (v : T) : s (t v) = v := Function.leftInverse_invFun t.injective v
  refine ⟨fun k => a (s k).1 + D (b (s k).2),?_⟩
  intro i j hij x
  obtain ⟨u,v,hv⟩ := ha x
  obtain ⟨r,w,hw⟩ := hb' i j hij v
  refine ⟨t (u,r),w,?_⟩
  simp only [st]
  change D ((A^i * B^j) w) = _
  change (A^i * B^j) w = v - b r at hw
  change D v = x - a u at hv
  rw [hw,map_sub,hv]
  abel

end Ninth.Library
