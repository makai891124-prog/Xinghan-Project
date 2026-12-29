import Begin
import Mathlib.Data.ZMod.Defs

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {I : Type}


/-- All controls are signs. The names 1 and 2 denote +1 and -1 in F₃. -/
def Live (s : I → Digit) : Prop := ∀ i, s i ≠ 0

/-- The order 2 minus 1 makes the difference of the coordinate function 1. -/
def vary (i : I) (f : (I → Digit) → Digit) (s : I → Digit) : Digit :=
  f (update s i 2) - f (update s i 1)

def mixed : List I → ((I → Digit) → Digit) → (I → Digit) → Digit
  | [], f => f
  | i :: l, f => mixed l (vary i f)

lemma Live.set {s : I → Digit} (h : Live s) (i : I) {a : Digit} (ha : a ≠ 0) :
    Live (update s i a) := by
  intro j
  by_cases he : j = i
  · subst j
    rwa [update_self]
  · rw [update_of_ne he]
    exact h j

lemma vary_sum (i : I) (f g : (I → Digit) → Digit) :
    vary i (fun s => f s + g s) = fun s => vary i f s + vary i g s := by
  funext s
  unfold vary
  exact add_sub_add_comm _ _ _ _

lemma vary_scale (i : I) (a : Digit) (f : (I → Digit) → Digit) :
    vary i (fun s => a * f s) = fun s => a * vary i f s := by
  funext s
  unfold vary
  rw [mul_sub]

lemma mixed_sum (l : List I) (f g : (I → Digit) → Digit) (s : I → Digit) :
    mixed l (fun t => f t + g t) s = mixed l f s + mixed l g s := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih => rw [mixed,vary_sum,mixed,mixed,ih]

lemma mixed_scale (l : List I) (a : Digit) (f : (I → Digit) → Digit) (s : I → Digit) :
    mixed l (fun t => a * f t) s = a * mixed l f s := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih => rw [mixed,vary_scale,mixed,ih]

theorem mixed_witness (l : List I) {f : (I → Digit) → Digit} {s : I → Digit}
    (hs : Live s) (h : mixed l f s ≠ 0) :
    ∃ t, Live t ∧ f t ≠ 0 ∧ ∀ i, i ∉ l → t i = s i := by
  induction l generalizing f with
  | nil => exact ⟨s,hs,h,fun _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨t,ht,hv,he⟩ := ih (f := vary i f) h
    have keep (a : Digit) (j : I) (hj : j ∉ i :: l) : update t i a j = s j := by
      rw [List.mem_cons,not_or] at hj
      rw [update_of_ne hj.1,he _ hj.2]
    by_cases h2 : f (update t i 2) = 0
    · have h1 : f (update t i 1) ≠ 0 := by
        intro e
        apply hv
        rw [vary,h2,e,sub_self]
      exact ⟨_,ht.set _ (show (1 : Digit) ≠ 0 by decide),h1,keep _⟩
    · exact ⟨_,ht.set _ (show (2 : Digit) ≠ 0 by decide),h2,keep _⟩

lemma mixed_zero (l : List I) (s : I → Digit) :
    mixed l (fun _ => 0) s = 0 := by
  by_contra h
  induction l with
  | nil => exact h rfl
  | cons i l ih =>
    apply ih
    have e : vary i (fun _ => 0) = (fun _ => 0) := by funext; simp [vary]
    rwa [mixed,e] at h

/-- At one fixed initial control we can test all sublists. This avoids
    assuming a favourable initial colouring. -/
lemma alternate : ∀ a b : Digit, a ≠ 0 → b ≠ 0 → b ≠ a →
    (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide

lemma update_detect {s : I → Digit} (hs : Live s) (i : I) {a : Digit} (ha : a ≠ 0)
    {f : (I → Digit) → Digit} (h0 : f s = 0) (h : f (update s i a) ≠ 0) :
    vary i f s ≠ 0 := by
  have ne : a ≠ s i := by
    intro e
    rw [e,update_eq_self] at h
    exact h h0
  unfold vary
  apply sub_ne_zero.mpr
  rcases alternate _ _ (hs i) ha ne with ⟨e,rfl⟩|⟨e,rfl⟩
  · rw [← e,update_eq_self,h0]
    exact h
  · rw [← e,update_eq_self,h0]
    exact h.symm

theorem detect_on {t s : I → Digit} (hs : Live s) (ht : Live t) (l : List I)
    (outside : ∀ i, i ∉ l → t i = s i)
    {f : (I → Digit) → Digit} (h : f t ≠ 0) :
    ∃ q, q.Sublist l ∧ mixed q f s ≠ 0 := by
  induction l generalizing t f with
  | nil =>
    have e : t = s := funext (fun i => outside i (by simp))
    exact ⟨[],List.Sublist.refl _,e ▸ h⟩
  | cons i l ih =>
    let w := update t i (s i)
    have hw := ht.set i (hs i)
    have away (j : I) (hj : j ∉ l) : w j = s j := by
      by_cases e : j = i
      · subst j
        exact update_self i (s i) t
      · rw [show w j = t j from update_of_ne e _ _,outside _ (by simp [e,hj])]
    by_cases h0 : f w = 0
    · have hv : vary i f w ≠ 0 := by
        apply update_detect hw i (ht i) h0
        rwa [update_idem,update_eq_self]
      obtain ⟨q,hq,hn⟩ := ih hw away hv
      exact ⟨i :: q,hq.cons_cons i,hn⟩
    · obtain ⟨q,hq,hn⟩ := ih hw away h0
      exact ⟨q,hq.cons i,hn⟩

theorem mixed_exact (f : (I → Digit) → Digit) {s : I → Digit} (hs : Live s)
    (l : List I) (all : ∀ i, i ∈ l) :
    (∃ t, Live t ∧ f t ≠ 0) ↔ ∃ q, q.Sublist l ∧ mixed q f s ≠ 0 := by
  constructor
  · rintro ⟨t,ht,h⟩
    exact detect_on hs ht l (fun i hi => (hi (all i)).elim) h
  · rintro ⟨q,_,h⟩
    obtain ⟨t,ht,hv,_⟩ := mixed_witness q hs h
    exact ⟨t,ht,hv⟩

end Xinghan.Plane
