import SeamSize

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

/-!
Optimality is about an arbitrary balanced table, measured by scalar field values.
No assertion of minimality for all subclasses of graph responses is made here.
-/

open Classical
abbrev Layer (n : ℕ) (P : ℕ → Prop) := {d : Retained n // P (cost d.1)}

namespace Palette
variable {n : ℕ} {K : Type} [Field K] (p : Palette K)

def readingsEquiv (n : ℕ) := Equiv.ofBijective _ (p.tomography n)

def tableFor (P : ℕ → Prop) (v : Layer n P → K) : Table K n :=
  p.fill ((p.readingsEquiv n).symm fun d =>
    if h : P (cost d.1) then v ⟨d,h⟩ else 0)

lemma tableFor_exact (P : ℕ → Prop) (v : Layer n P → K) : p.Exact (p.tableFor P v) :=
  p.fill_exact _

lemma tableFor_on (P : ℕ → Prop) (v : Layer n P → K) (d : Layer n P) :
    p.moment (p.tableFor P v) d.1.1 = v d := by
  let u : Retained n → K := fun b => if h : P (cost b.1) then v ⟨b,h⟩ else 0
  have h := congrFun ((p.readingsEquiv n).apply_symm_apply u) d.1
  exact h.trans (by simp [u,d.2])

lemma tableFor_off (P : ℕ → Prop) (v : Layer n P → K) (d : Retained n) (h : ¬P (cost d.1)) :
    p.moment (p.tableFor P v) d.1 = 0 := by
  let u : Retained n → K := fun b => if h : P (cost b.1) then v ⟨b,h⟩ else 0
  have hh := congrFun ((p.readingsEquiv n).apply_symm_apply u) d
  exact hh.trans (by simp [u,h])

def Measures {T : Type} (P : ℕ → Prop) (test : T → Word n) : Prop :=
  ∀ f, p.Exact f → (∀ i, p.moment f (test i) = 0) → ∀ d, P (cost d) → p.moment f d = 0

lemma enough (n : ℕ) {P : ℕ → Prop} (h : Down P) :
    p.Measures P (fun i : Layer n P => i.1.1) := by
  intro f hf h0
  exact (p.two_directions n).1 P h f hf (fun d hd hp => h0 ⟨⟨d,hd⟩,hp⟩)

/-- Even an alternative list that can use high-cost tests must be at least this long. -/
theorem minimum {T : Type} [Fintype T] {P : ℕ → Prop} (test : T → Word n)
    (hm : p.Measures P test) : Fintype.card (Layer n P) ≤ Fintype.card T := by
  let : Finite K := p.finite_field
  let : Fintype K := Fintype.ofFinite _
  let m := fun (v : Layer n P → K) (t : T) => p.moment (p.tableFor P v) (test t)
  have hi : Function.Injective m := by
    intro u v he
    let f := fun x => p.tableFor P u x - p.tableFor P v x
    have hf : p.Exact f := by
      intro x hx
      simp only [f,p.tableFor_exact P u x hx,p.tableFor_exact P v x hx,sub_zero]
    have eq (d : Word n) : p.moment f d =
        p.moment (p.tableFor P u) d - p.moment (p.tableFor P v) d := by
      simp only [moment, f, sub_mul, Finset.sum_sub_distrib]
    have hz : ∀ t, p.moment f (test t) = 0 := fun t =>
      (eq _).trans (sub_eq_zero.mpr (congrFun he t))
    funext d
    have h := hm f hf hz _ d.2
    rw [eq,p.tableFor_on P u d,p.tableFor_on P v d] at h
    exact sub_eq_zero.mp h
  have h := Fintype.card_le_of_injective m hi
  rw [Fintype.card_fun, Fintype.card_fun] at h
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp h

theorem omit_one (d : Retained n) :
    ∃ f : Table K n, p.Exact f ∧ p.moment f d.1 = 1 ∧
      (∀ e : Retained n, e ≠ d → p.moment f e.1 = 0) ∧
      ∀ e, cost e < cost d.1 ∨ cost e % 3 ≠ cost d.1 % 3 → p.moment f e = 0 := by
  obtain ⟨u,hu⟩ := (p.tomography n).surjective (fun e => if e = d then 1 else 0)
  have he (e : Retained n) (h : e ≠ d) : p.moment (p.fill u) e.1 = 0 :=
    (congrFun hu e).trans (ite_eq_right h)
  refine ⟨p.fill u, p.fill_exact u, (congrFun hu d).trans (ite_eq_left rfl), he, ?_⟩
  refine (p.two_directions n).1 (fun b => b < cost d.1 ∨ b % 3 ≠ cost d.1 % 3)
    ?hp _ (p.fill_exact u) ?hz
  case hz =>
    intro e hk hprice
    exact he ⟨e,hk⟩ (fun h => by
      have h' : e = d.1 := congrArg Subtype.val h
      simp [h'] at hprice)
  case hp =>
    intro a b h le eq
    exact h.imp le.trans_lt (fun hne h' => hne (eq.symm.trans h'))

end Palette
end Xinghan.Boundary
