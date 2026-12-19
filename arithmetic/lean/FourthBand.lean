import AdjacentBand
namespace Xinghan.Adjacent
variable {m : ℕ} {e : ℝ} {g : ℕ → ℕ → ℝ}

def Triples (m : ℕ) (g : ℕ → ℕ → ℝ) (e : ℝ) : Prop :=
  ∀ i j k : ℕ, 1 ≤ i → i ≤ 2*m → 1 ≤ j → j ≤ 2*m → 1 ≤ k → k ≤ 2*m →
    3*m+1 ≤ i+j+k → i+j+k ≤ 3*m+3 → |1 + g i j + g i k + g j k| ≤ e

def drift (m : ℕ) (e : ℝ) := (2*((2*m:ℕ):ℝ)+1)*(2*e)
def spread (m : ℕ) (e : ℝ) := ((2*m:ℕ):ℝ) * drift m e
def error (m : ℕ) (e : ℝ) := 4*spread m e + e

theorem step_pair (he : 0 ≤ e) (hr : Triples m g e)
    (i j : ℕ) (hi : 1 ≤ i) (hi' : i < 2*m) (hj : 1 ≤ j) (hj' : j ≤ 2*m)
    (hs : m+1 ≤ i+j) (ht : i+j ≤ 3*m+1) :
    |g (i+1) j - g i j| ≤ drift m e := by
  let h := fun r => g (i+1) r - g i r
  have hw : Row (2*m) (3*m+1-i) h (2*e) := by
    intro r k h₁ h₂ h₃ h₄ hk
    have h0 := hr i r k hi (by omega) h₁ h₂ h₃ h₄ (by omega) (by omega)
    have h1 := hr (i+1) r k (by omega) (by omega) h₁ h₂ h₃ h₄ (by omega) (by omega)
    unfold h
    rw [abs_le] at h0 h1 ⊢
    constructor <;> linarith
  exact adjacent (A:=3*m+1-i) (l:=2*m) (by positivity) (by omega) (by omega)
    hw j hj hj' (by omega) (by omega)

theorem to_mid (he : 0 ≤ e) (hr : Triples m g e)
    (i j : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 2*m) (hj : 1 ≤ j) (hj' : j ≤ 2*m)
    (hs : m+1 ≤ i+j) (ht : i+j ≤ 3*m+2) :
    |g i j - g m j| ≤ spread m e := by
  apply span (l:=2*m) (fun t => g t j) (by unfold drift; positivity) hi' (by omega)
  intro t h₁ h₂
  exact step_pair he hr t j (by omega) (by omega) hj hj' (by omega) (by omega)

theorem pinned (he : 0 ≤ e) (hr : Triples m g e) (hsym : ∀ i j, g i j = g j i)
    (i j : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 2*m) (hj : 1 ≤ j) (hj' : j ≤ 2*m)
    (hs : m+1 ≤ i+j) (ht : i+j ≤ 3*m+2) :
    |g i j + 1/3| ≤ error m e := by
  have h₁ := to_mid he hr i j hi hi' hj hj' hs ht
  have h₂ := to_mid he hr j m hj hj' (by omega) (by omega) (by omega) (by omega)
  have h₃ := to_mid he hr (m+1) m (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have h₄ := hr m m (m+1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  rw [hsym j m] at h₂
  rw [hsym (m+1) m] at h₃
  unfold error
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith

/-- Abstract four-prime collision. No bound on response coefficients. -/
theorem fourth {f : ℕ → ℝ} (hm : 2 ≤ m) (he : 0 ≤ e) (hr : Triples m g e)
    (hsym : ∀ i j, g i j = g j i)
    (hl : ∀ i j : ℕ, 1 ≤ i → i ≤ 2*m → 1 ≤ j → j ≤ 2*m →
      (i+j=3*m+1 ∨ i+j=3*m+2) → g i j = (f i + f j)/2 - 1)
    (hs : ∀ i j : ℕ, 1 ≤ i → i ≤ 2*m → 1 ≤ j → j ≤ 2*m →
      (i+j=m+1 ∨ i+j=m+2) → |g i j + (f i + f j)/2| ≤ e) :
    1/3 ≤ 2*(2*((2*m:ℕ):ℝ)+1)*(2*(error m e + e)) := by
  let b := 2*(error m e + e)
  have hb : 0 ≤ b := by unfold b error spread drift; positivity
  have hlong : Row (2*m) (3*m+1) (fun i => f i - 2/3) b := by
    intro i j hi hi' hj hj' hd
    have ht := pinned he hr hsym i j hi hi' hj hj' (by omega) (by omega)
    have hw := hl i j hi hi' hj hj' (by omega)
    unfold b
    rw [abs_le] at ht ⊢
    constructor <;> linarith
  have hshort : Row (2*m) (m+1) (fun i => f i - 1/3) b := by
    intro i j hi hi' hj hj' hd
    have ht := pinned he hr hsym i j hi hi' hj hj' (by omega) (by omega)
    have hw := hs i j hi hi' hj hj' (by omega)
    unfold b
    rw [abs_le] at ht hw ⊢
    constructor <;> linarith
  have h₁ := adjacent (l:=2*m) (A:=3*m+1) hb (by omega) (by omega)
    hlong (m+1) (by omega) (by omega) (by omega) (by omega)
  have h₂ := adjacent (l:=2*m) (A:=m+1) hb (by omega) (by omega)
    hshort (m+1) (by omega) (by omega) (by omega) (by omega)
  unfold b at h₁ h₂
  linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2]
end Xinghan.Adjacent
