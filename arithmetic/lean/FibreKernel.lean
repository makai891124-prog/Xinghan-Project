import Mathlib
namespace Xinghan.FibreKernel
open Finset
variable {α : Type*} [DecidableEq α]
noncomputable section
set_option maxHeartbeats 1100000

def tensor (U : Finset α) (v w : α → ℝ) (s : Finset α) : ℝ :=
  (∏ i ∈ s, v i) * (∏ i ∈ U \ s, w i)
def mass (h : α → ℝ) (s : Finset α) : ℝ := ∏ i ∈ s, h i
def total (U : Finset α) (h : α → ℝ) := ∏ i ∈ U, (1+h i)
def neg (r : Finset α) (i : α) : ℝ := if i ∈ r then -1 else 1
def off (h : α → ℝ) (r : Finset α) (i : α) : ℝ := if i ∈ r then h i else 1
def psi (U : Finset α) (h : α → ℝ) (r : Finset α) := tensor U (neg r) (off h r)
def K (U : Finset α) (h : α → ℝ) (D : Finset (Finset α)) (s : Finset α) :=
   ∑ r ∈ D, psi U h r s

theorem factor (U : Finset α) (h a b c d : α → ℝ) :
    ∑ s ∈ U.powerset, mass h s * (tensor U a b s * tensor U c d s) =
      ∏ i ∈ U, (h i * (a i * c i) + b i * d i) := by
  rw [prod_add (fun i => h i * (a i * c i)) (fun i => b i * d i)]
  apply sum_congr rfl
  intro s hs
  simp only [mass,tensor,prod_mul_distrib]
  ring

theorem total_mass (U : Finset α) (h : α → ℝ) :
    ∑ s ∈ U.powerset, mass h s = total U h := by
  simpa [mass,total,add_comm] using (prod_add h (fun _ => 1) U).symm

theorem indicator (U d s : Finset α) (hd : d ⊆ U) :
   tensor U (fun _ => 1) (fun i => if i ∈ d then 0 else 1) s =
   if d ⊆ s then 1 else 0 := by
  unfold tensor
  rw [prod_const_one,one_mul]
  by_cases a : d ⊆ s
  · simp only [a,↓reduceIte]
    exact prod_eq_one (fun i hi => by
      have hh : i ∉ d := fun h => (mem_sdiff.mp hi).2 (a h)
      simp [hh])
  · obtain ⟨i,hi,hn⟩ := not_subset.mp a
    simp only [a,↓reduceIte]
    exact prod_eq_zero (mem_sdiff.mpr ⟨hd hi,hn⟩) (by simp [hi])

theorem orthogonal (U : Finset α) (h : α → ℝ) {r t : Finset α}
    (hr : r ⊆ U) (ht : t ⊆ U) :
    ∑ s ∈ U.powerset, mass h s * (psi U h r s * psi U h t s) =
      if r = t then total U h * mass h r else 0 := by
  unfold psi
  rw [factor]
  by_cases he : r = t
  · subst t
    simp only [↓reduceIte]
    have hz : mass h r = ∏ i ∈ U, off h r i := by
      unfold off
      rw [← prod_filter]
      have hf : U.filter (· ∈ r) = r := by ext i; simp; exact fun a => hr a
      rw [hf]; rfl
    rw [hz,total,← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    by_cases a : i ∈ r <;> simp [off,neg,a] <;> ring
  · simp only [he,↓reduceIte]
    by_cases u : r ⊆ t
    · obtain ⟨i,hi,hn⟩ := not_subset.mp (show ¬t ⊆ r from fun h => he (Subset.antisymm u h))
      exact prod_eq_zero (ht hi) (by simp [neg,off,hi,hn])
    · obtain ⟨i,hi,hn⟩ := not_subset.mp u
      exact prod_eq_zero (hr hi) (by simp [neg,off,hi,hn])

theorem K_read (U : Finset α) (h : α → ℝ) (D : Finset (Finset α))
    (hD : D ⊆ U.powerset) {r : Finset α} (hr : r ∈ D) :
    ∑ s ∈ U.powerset, mass h s * (psi U h r s * K U h D s) =
      total U h * mass h r := by
  simp only [K,mul_sum]
  rw [sum_comm]
  rw [sum_eq_single_of_mem r hr]
  · simpa using orthogonal U h (mem_powerset.mp (hD hr)) (mem_powerset.mp (hD hr))
  intro t ht hne
  simpa [Ne.symm hne] using orthogonal U h (mem_powerset.mp (hD hr)) (mem_powerset.mp (hD ht))

theorem K_square (U : Finset α) (h : α → ℝ) (D : Finset (Finset α))
    (hD : D ⊆ U.powerset) :
    ∑ s ∈ U.powerset, mass h s * (K U h D s)^2 =
      total U h * ∑ r ∈ D, mass h r := by
  have eq (s) : mass h s * (K U h D s)^2 =
      ∑ r ∈ D, mass h s * (psi U h r s * K U h D s) := by
    rw [← mul_sum,← sum_mul, pow_two]; rfl
  simp_rw [eq]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun _ hr => K_read U h D hD hr

def hit (d s : Finset α) : ℝ := if d ⊆ s then 1 else 0
def baseMass (U : Finset α) (h : α → ℝ) (d : Finset α) : ℝ :=
  ∏ i ∈ U, if i ∈ d then h i else 1 + h i

theorem mixed (U : Finset α) (h : α → ℝ) {r d : Finset α}
    (hr : r ⊆ U) (hd : d ⊆ U) :
    ∑ s ∈ U.powerset, mass h s * (psi U h r s * hit d s) =
       if r ⊆ d then (-1:ℝ)^r.card * baseMass U h d else 0 := by
  have e (s : Finset α) : hit d s =
      tensor U (fun _ => 1) (fun i => if i ∈ d then 0 else 1) s :=
    (indicator U d s hd).symm
  simp_rw [e,psi]
  rw [factor]
  by_cases hs : r ⊆ d
  · simp only [hs,↓reduceIte]
    have he : (∏ i ∈ U, neg r i) = (-1:ℝ)^r.card := by
      unfold neg
      rw [← prod_filter]
      have h' : U.filter (· ∈ r) = r := by ext i; simp; exact fun a => hr a
      rw [h', prod_const]
    rw [← he,baseMass,← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    by_cases hi' : i ∈ r
    · simp [neg,off,hi',hs hi']
    by_cases h' : i ∈ d <;> simp [neg,off,h',hi']; ring
  · simp only [hs,↓reduceIte]
    obtain ⟨i,hi,hn⟩ := not_subset.mp hs
    exact prod_eq_zero (hr hi) (by simp [neg,off,hi,hn])

theorem reads_hit (U : Finset α) (h : α → ℝ) (D : Finset (Finset α))
    (hD : D ⊆ U.powerset) {d : Finset α} (hd : d ∈ D) (cl : d.powerset ⊆ D) :
    ∑ s ∈ U.powerset, mass h s * (K U h D s * hit d s) =
      if d = ∅ then total U h else 0 := by
  simp only [K,sum_mul,mul_sum]
  rw [sum_comm]
  have eq := fun (r : Finset α) (hr : r ∈ D) => mixed U h
    (mem_powerset.mp (hD hr)) (mem_powerset.mp (hD hd))
  rw [sum_congr rfl eq, ← sum_filter]
  have hf : D.filter (· ⊆ d) = d.powerset := by
    ext r
    simp only [mem_filter,mem_powerset]
    exact and_iff_right_of_imp (fun h => cl (mem_powerset.mpr h))
  rw [hf,← sum_mul]
  by_cases he : d = ∅
  · subst d; simp [baseMass,total]
  · have hz : (∑ r ∈ d.powerset, (-1:ℝ)^r.card) = 0 := by
      exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty (nonempty_iff_ne_empty.mpr he)
    simp [hz,he]

theorem reproduces (U : Finset α) (h : α → ℝ) (D : Finset (Finset α))
    (hD : D ⊆ U.powerset) (h0 : ∅ ∈ D) (cl : ∀ d ∈ D, d.powerset ⊆ D)
    (w : Finset α → ℝ) :
    ∑ s ∈ U.powerset, mass h s * (K U h D s * ∑ d ∈ D, w d * hit d s) =
      w ∅ * total U h := by
  rw [show (∑ s ∈ U.powerset, mass h s * (K U h D s * ∑ d ∈ D, w d * hit d s)) =
      ∑ s ∈ U.powerset, ∑ d ∈ D, w d * (mass h s * (K U h D s * hit d s)) by
        simp only [mul_sum]
        apply sum_congr rfl
        intro s hs
        apply sum_congr rfl
        intro d hd
        ring]
  rw [sum_comm, sum_eq_single_of_mem ∅ h0]
  · rw [← mul_sum,reads_hit U h D hD h0 (cl _ h0)]; simp
  intro d hd hn
  rw [← mul_sum,reads_hit U h D hD hd (cl _ hd)]
  simp [hn]

end
end Xinghan.FibreKernel

