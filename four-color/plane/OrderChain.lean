import Payment

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {I R D : Type} [Fintype I] [Fintype R]


/-- A final switch with a nonzero reading removes the outstanding
    nonvanishing requirement, for any target and all outside presets. -/
lemma pay_all (A : R → I → Digit) (y : R → Digit) {l : List I} {i : I}
    (hi : i ∉ l) (seen : dot y (column A i) ≠ 0)
    (ready : CanPay A y l (fun _ => True)) (c : R → Digit) :
    ∃ s, Exactly s (i :: l) ∧ resultVec A s = c := by
  obtain ⟨t,ht,keep⟩ := make_live _ (dot y c) seen
  apply affix A hi ht
  apply ready _ trivial
  rwa [dot_sub_right,view_response]

theorem pay_frozen (A : R → I → Digit) (y : R → Digit) {l : List I} {i : I}
    (hi : i ∉ l) (seen : dot y (column A i) ≠ 0)
    (ready : CanPay A y l (fun _ => True)) (c : R → Digit) {s : I → Digit}
    (hs : Live s) :
    ∃ t, Live t ∧ resultVec A t = c ∧ ∀ a, a ∉ i :: l → t a = s a := by
  let u := fun a => if a ∈ i :: l then 0 else s a
  obtain ⟨v,hv,e⟩ := pay_all A y hi seen ready (c - resultVec A u)
  have fix (a : I) (ha : a ∉ i :: l) : (v+u) a = s a := by
    rw [Pi.add_apply,not_not.mp (mt (hv a).mp ha),zero_add]
    exact ite_eq_right ha
  refine ⟨v+u,?_,by rw [result_add,e,sub_add_cancel],fix⟩
  intro a
  by_cases ha : a ∈ i :: l
  · rw [Pi.add_apply, show u a = 0 from ite_eq_left ha,add_zero]
    exact (hv a).mpr ha
  · rw [fix _ ha]
    exact hs _

/-- A reverse order solves the triangular part. W can be specified by
    equations requiring the remaining rows to vanish identically. -/
def low (order : R → ℕ) (n : ℕ) (c : R → Digit) : Prop :=
  ∀ x, n ≤ order x → c x = 0

def starts (A : R → I → Digit) (order : R → ℕ) (n : ℕ) (i : I) : Prop :=
  ∀ x, n < order x → A x i = 0

omit [Fintype I] [Fintype R] in
theorem low_line (A : R → I → Digit) (order : R → ℕ) (p : R) (i : I)
    (hp : order p = 0) (inj : Injective order)
    (first : starts A order 0 i) (nz : A p i ≠ 0) (c : R → Digit)
    (h : low order 1 c) : ∃ t, c = response A i t := by
  have unit : ∀ a : Digit, a ≠ 0 → a * a = 1 := by decide
  refine ⟨A p i * c p,funext fun z => ?_⟩
  unfold response
  by_cases hz : z = p
  · subst z
    rw [← mul_assoc,unit _ nz,one_mul]
  · have he : order z ≠ 0 := fun e => hz (inj (e.trans hp.symm))
    rw [h _ (by omega),first _ (by omega),zero_mul]

omit [Fintype I] [Fintype R] in
theorem low_pair (A : R → I → Digit) (order : R → ℕ) (inj : Injective order)
    {n : ℕ} {p : R} (hp : order p = n) {i j : I}
    (fi : starts A order n i) (fj : starts A order n j)
    (nz : A p i ≠ 0) {d : Digit} (w : A p j * d = A p i)
    (c : R → Digit) (hc : low order (n+1) c) :
    ∃ r, ∀ s t, s + t = r →
      low order n (c - response A i s - response A j (d*t)) := by
  have unit : ∀ a : Digit, a ≠ 0 → a * a = 1 := by decide
  refine ⟨A p i * c p,?_⟩
  intro s t he z hz
  simp only [Pi.sub_apply,response]
  by_cases hl : n = order z
  · have e : z = p := inj (hl.symm.trans hp.symm)
    rw [e,← mul_assoc (A p j),w,sub_sub,← mul_add,he,← mul_assoc,unit _ nz,one_mul,sub_self]
  · rw [hc z (by omega),fi z (by omega),fj z (by omega),zero_mul,zero_mul,sub_zero,sub_zero]

end Xinghan.Plane
