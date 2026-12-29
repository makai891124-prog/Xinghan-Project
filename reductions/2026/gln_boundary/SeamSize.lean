import SeamBound

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

/-!
  The retained questions and the possible words have equal cardinality.
  Both sets in arity n+1 are equivalent to complements in arity n.
-/

open Classical

abbrev Retained (n : ℕ) := { d : Word n // keep d }
variable {n : ℕ}

def nextKeep (d : Retained (n+1)) : {e : Word n // ¬keep e} :=
  ⟨turn (drop d.1), ((keep_iff _).mp d.2).2⟩

def keepEquiv (n : ℕ) : Retained (n+1) ≃ {e : Word n // ¬keep e} where
  toFun := nextKeep
  invFun e := ⟨push 0 (turn e.1), by simpa [keep_push] using e.2⟩
  left_inv d := by
    apply Subtype.ext
    simp only [nextKeep, turn_turn]
    rw [← ((keep_iff _).mp d.2).1, recover]
  right_inv e := by apply Subtype.ext; simp [nextKeep]

def size (n : ℕ) := Fintype.card (Retained n)

lemma words (n : ℕ) : Fintype.card (Word n) = 3^n := by
  simp [Word,D]

lemma size_step (n : ℕ) : size (n+1) = 3^n - size n := by
  rw [size, Fintype.card_congr (keepEquiv n), Fintype.card_subtype_compl, words]
  rfl

lemma size_zero : size 0 = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  exact ⟨⟨fun _ => 0, by rw [keep]; trivial⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩

lemma size_pair (n : ℕ) : size (n+1) + size n = 3^n := by
  have h : size n ≤ Fintype.card (Word n) :=
    Fintype.card_le_of_injective _ (Subtype.val_injective (p := @keep n))
  rw [words] at h
  rw [size_step, Nat.sub_add_cancel h]

theorem size_formula (n : ℕ) : 4 * (size n : ℤ) = 3^n + 3*(-1)^n := by
  induction n with
  | zero => simp [size_zero]
  | succ n ih =>
    have h : (size (n+1):ℤ) + size n = 3^n := by exact_mod_cast size_pair n
    rw [pow_succ, pow_succ]
    linarith

namespace Palette
variable {K : Type} [Field K] (p : Palette K)

abbrev Valid (n : ℕ) := {x : Word n // p.charge x = 0}

def nextValid (x : p.Valid (n+1)) : {y : Word n // ¬p.charge y = 0} := by
  refine ⟨drop x.1, fun hy => ?_⟩
  have h := x.2
  rw [← recover x.1, charge_push, hy, add_zero] at h
  exact p.nz _ h

lemma head_eq (x : p.Valid (n+1)) : p.c (x.1 0) = p.charge (drop x.1) := by
  have h := x.2
  rwa [← recover x.1, charge_push, p.add_zero_iff] at h

lemma nextValid_bijective (n : ℕ) : Function.Bijective (p.nextValid (n := n)) := by
  constructor
  · intro x y hxy
    have h : drop x.1 = drop y.1 := congrArg Subtype.val hxy
    have h0 := p.injective ((p.head_eq x).trans ((congrArg p.charge h).trans (p.head_eq y).symm))
    apply Subtype.ext
    calc
      x.1 = push (x.1 0) (drop x.1) := (recover _).symm
      _ = push (y.1 0) (drop y.1) := by rw [h0,h]
      _ = y.1 := recover _
  · rintro ⟨y,hy⟩
    obtain ⟨b,hb⟩ := p.onto _ hy
    exact ⟨⟨push b y, by rw [charge_push, hb, p.twice]⟩, Subtype.ext (drop_push b y)⟩

theorem valid_size (n : ℕ) : Fintype.card (p.Valid n) = size n := by
  induction n with
  | zero =>
    rw [size_zero]
    apply Fintype.card_eq_one_iff.mpr
    exact ⟨⟨fun _ => 0, by simp [charge]⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
  | succ n ih =>
    rw [Fintype.card_congr (Equiv.ofBijective _ (p.nextValid_bijective n)),
      Fintype.card_subtype_compl, words, size_step, ← ih]

def fill (u : p.Valid n → K) (x : Word n) : K :=
  if h : p.charge x = 0 then u ⟨x,h⟩ else 0

lemma fill_exact (u : p.Valid n → K) : p.Exact (p.fill u) := by
  intro x hx
  simp [fill,hx]

@[simp] lemma fill_valid (u : p.Valid n → K) (x : p.Valid n) : p.fill u x.1 = u x := by
  simp [fill,x.2]

lemma same {f g : Table K n} (hf : p.Exact f) (hg : p.Exact g)
    (h : ∀ d, keep d → p.moment f d = p.moment g d) : f = g := by
  have he : p.Exact (fun x => f x - g x) := by
    intro x hx
    simp only [hf x hx,hg x hx,sub_zero]
  have hm (d : Word n) : p.moment (fun x => f x - g x) d =
      p.moment f d - p.moment g d := by simp only [moment, sub_mul, Finset.sum_sub_distrib]
  funext x
  exact sub_eq_zero.mp (p.complete he (fun d hd => by rw [hm,h d hd,sub_self]) x)

def readout (u : p.Valid n → K) (d : Retained n) : K := p.moment (p.fill u) d.1

include p in
lemma finite_field : Finite K := by
  let c : Option D → K := fun a => a.elim 0 p.c
  have sur : Function.Surjective c := by
    intro y
    by_cases h : y = 0
    · exact ⟨none,h.symm⟩
    obtain ⟨a,ha⟩ := p.onto y h
    exact ⟨some a,ha⟩
  exact Finite.of_surjective c sur

theorem tomography (n : ℕ) : Function.Bijective (p.readout (n := n)) := by
  let : Finite K := p.finite_field
  let : Fintype K := Fintype.ofFinite _
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro u v h
    have he := p.same (p.fill_exact u) (p.fill_exact v) (fun d hd => congrFun h ⟨d,hd⟩)
    funext x
    simpa only [fill_valid] using congrFun he x.1
  · rw [Fintype.card_fun, Fintype.card_fun, p.valid_size]
    rfl

end Palette
end Xinghan.Boundary
