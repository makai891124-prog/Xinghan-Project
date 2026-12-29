import SeamProgram
import SeamMinimum

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)

open Classical

/-- Glue two open diagrams by summing over the same word. -/
def partner (f g : Table K n) := ∑ x, f x * g x

lemma cap_moment {f : Table K (n+3)} (hf : p.Exact f) (d : Word (n+3)) :
    partner f (p.network (program d)) = p.moment f d := by
  apply Finset.sum_congr rfl
  intro x _
  rw [p.program_on]
  by_cases h : p.charge x = 0
  · simp [balanced,h]
  · simp [hf x h]

theorem same_by_caps {f g : Table K (n+3)} (hf : p.Exact f) (hg : p.Exact g) :
    f = g ↔ ∀ d : Retained (n+3),
      partner f (p.network (program d.1)) = partner g (p.network (program d.1)) := by
  constructor
  · rintro rfl d; rfl
  · intro h
    exact p.same hf hg fun d hd => (p.cap_moment hf d).symm.trans
      ((h ⟨d,hd⟩).trans (p.cap_moment hg d))

def blend (c : Retained (n+3) → K) : Table K (n+3) :=
  fun x => ∑ d, c d * p.network (program d.1) x

lemma blend_exact (c : Retained (n+3) → K) : p.Exact (p.blend c) := by
  intro x hx
  simp [blend,p.program_on,balanced,hx]

lemma blend_zero (c : Retained (n+3) → K) (hz : ∀ x, p.blend c x = 0) :
    ∀ d, c d = 0 := by
  let v := fun d : Word (n+3) => if h : keep d then c ⟨d,h⟩ else 0
  have off (d : Word (n+3)) (h : ¬keep d) : v d = 0 := by simp [v,h]
  have he (x : Word (n+3)) (hx : p.charge x = 0) : p.eval v x = 0 := by
    rw [eval, ← Fintype.sum_subtype_add_sum_subtype keep]
    have hn : (∑ d : {d : Word (n+3) // ¬keep d}, v d.1 * p.mark d.1 x) = 0 :=
      Finset.sum_eq_zero fun d _ => by rw [off d.1 d.2, zero_mul]
    rw [hn,add_zero,← hz x]
    apply Finset.sum_congr rfl
    intro d _
    simp [v,d.2,program_on,balanced,hx]
  have hi := (p.two_directions (n+3)).2 (fun _ => True) (fun _ _ _ _ _ => trivial)
    v he (fun d hd _ => off d hd)
  intro d
  simpa only [v,dite_eq_left d.2] using hi d.1 trivial

def pairing (d e : Retained (n+3)) : K :=
  partner (p.network (program d.1)) (p.network (program e.1))

lemma pairing_left (c : Retained (n+3) → K)
    (hz : ∀ e, (∑ d, c d * p.pairing d e) = 0) : ∀ d, c d = 0 := by
  apply p.blend_zero
  apply p.complete (p.blend_exact c)
  intro e he
  rw [← p.cap_moment (p.blend_exact c)]
  have h := hz ⟨e,he⟩
  simp only [pairing,partner,Finset.mul_sum] at h
  simp only [partner,blend,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  exact h

/-- Any separated exact contraction of this family needs at least
    size (n+3) scalar channels, even if the two encoders are nonlinear. -/
theorem separation_rank {T : Type} [Fintype T] (n : ℕ)
    (l r : Retained (n+3) → T → K)
    (factor : ∀ d e, p.pairing d e = ∑ i, l d i * r e i) :
    size (n+3) ≤ Fintype.card T := by
  let : Finite K := p.finite_field
  let : Fintype K := Fintype.ofFinite _
  let A := fun (v : Retained (n+3) → K) (i : T) => ∑ d, v d * l d i
  have formula (v : Retained (n+3) → K) (e : Retained (n+3)) :
      (∑ d, v d * p.pairing d e) = ∑ i, A v i * r e i := by
    simp only [A,factor,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  have hi : Function.Injective A := by
    intro u v h
    have hz (e : Retained (n+3)) : (∑ d, (u d - v d) * p.pairing d e) = 0 := by
      simp only [sub_mul,Finset.sum_sub_distrib,formula,h,sub_self]
    funext d
    exact sub_eq_zero.mp (p.pairing_left (fun i => u i - v i) hz d)
  have h := Fintype.card_le_of_injective A hi
  rw [Fintype.card_fun, Fintype.card_fun] at h
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp h

/-- Coordinates indexed by valid words attain that lower bound. -/
theorem separation_attained (n : ℕ) :
    ∃ encoder : Retained (n+3) → p.Valid (n+3) → K,
      (Fintype.card (p.Valid (n+3)) = size (n+3)) ∧
      ∀ d e, p.pairing d e = ∑ x, encoder d x * encoder e x := by
  refine ⟨fun d x => p.network (program d.1) x.1, p.valid_size _, ?_⟩
  intro d e
  rw [pairing,partner, ← Fintype.sum_subtype_add_sum_subtype (fun x => p.charge x = 0)]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro x _
  simp [p.program_on,balanced,x.2]

end Palette
end Xinghan.Boundary
