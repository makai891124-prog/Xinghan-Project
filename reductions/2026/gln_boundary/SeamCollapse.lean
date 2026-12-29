import SeamRoute

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)

open Classical

def shallow (f : Table K n) : Prop :=
  ∀ d, cost d ≤ n → p.moment f d = 0

def TestsFace (n : ℕ) : Prop :=
  ∀ f : Table K n, p.OnFace f → p.shallow f → ∀ x, f x = 0

lemma shallow_rot {f : Table K (n+1)} (h : p.shallow f) :
    p.shallow (rotated f) := by
  intro d hd
  obtain ⟨e,rfl⟩ := (spin n).surjective d
  rw [p.rotate_moment]
  exact h e (by rwa [cost_spin] at hd)

lemma exact_face {f : Table K n} (h : p.OnFace f) : p.Exact f := by
  intro x hx
  by_contra hh
  exact hx (p.face_balanced (h x hh))

lemma prefix_pair {f : Table K (n+2)} (hf : p.OnFace f) {x : Word n} {a b : D}
    (h : f (push a (push b x)) ≠ 0) : p.c a + p.c b = p.charge x := by
  have h0 := p.face_balanced (hf _ h)
  rwa [charge_push,charge_push,← add_assoc,p.add_zero_iff] at h0

def collapse (f : Table K (n+2)) (x : Word (n+1)) : K :=
  if p.charge x = 0 then p.c (x 0) * pushed (pushed f) (drop x) else 0

lemma collapse_face {f : Table K (n+2)} (hf : p.OnFace f) :
    p.OnFace (p.collapse f) := by
  apply word_cases
  intro c x h
  simp only [collapse,charge_push,p.add_zero_iff,push_zero,drop_push] at h
  split at h
  next hc =>
    have hs := right_ne_zero_of_mul h
    by_contra hn
    apply hs
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro a _
    by_contra ha
    exact hn (p.face_merge (hf _ ha) ((p.prefix_pair hf ha).trans hc.symm))
  next => exact (h rfl).elim

lemma collapse_sum (f : Table K (n+2)) (x : Word n) :
    pushed (p.collapse f) x = p.charge x * pushed (pushed f) x := by
  simp only [pushed,collapse,charge_push,p.add_zero_iff,push_zero,drop_push]
  by_cases hx : p.charge x = 0
  · simp [hx,p.nz]
  obtain ⟨a,ha⟩ := p.onto _ hx
  rw [← ha]
  simp [p.injective.eq_iff]

lemma forget_any (g : Table K (n+1)) (d : Word n) :
    p.moment (pushed g) d = p.moment g (push 0 d) := by
  rw [moment,moment,sum_push, Finset.sum_comm (f := fun a x =>
    g (push a x) * p.mark (push 0 d) (push a x))]
  simp only [pushed,Finset.sum_mul,mark_push,Fin.val_zero,pow_zero,one_mul]

lemma collapse_shallow {f : Table K (n+2)} (hf : p.OnFace f) (h : p.shallow f) :
    p.shallow (p.collapse f) := by
  have hm (d : Word n) (hd : cost d ≤ n+2) : p.moment (pushed (pushed f)) d = 0 := by
    have hh := h (push 0 (push 0 d)) (by simpa using hd)
    rwa [p.forget_any,p.forget_any]
  apply word_cases
  intro c d hd
  rw [p.pushed_moment (p.exact_face (p.collapse_face hf))]
  rw [cost_push] at hd
  have hp : Down (fun a => a ≤ n+2) := fun _ _ h le _ => le.trans h
  have h0 := p.lift_zero hp _ hm (c.val+1) d (by omega)
  refine Eq.trans (Finset.sum_congr rfl ?_) h0
  intro x _
  rw [p.collapse_sum,pow_succ]
  ring

lemma same_pair {a b u v : D} (hab : a ≠ b) (he : p.c u + p.c v = p.c a + p.c b) :
    u = a ∧ v = b ∨ u = b ∧ v = a := by
  by_cases h : a = u
  · subst u
    exact Or.inl ⟨rfl,p.injective (add_left_cancel he)⟩
  have hw : p.wires a b u v := by
    refine ⟨?_, fun hh => h (p.injective ((p.add_zero_iff _ _).mp hh))⟩
    apply (p.add_zero_iff _ _).mp
    rw [add_add_add_comm,he,p.twice]
  exact Or.inr (((p.wires_iff _ _ _ _).mp hw).resolve_left (fun ha => hab ha.1)).2

lemma pair_sum {f : Table K (n+2)} (hf : p.OnFace f)
    (x : Word n) {a b : D} (hab : a ≠ b) (he : p.c a + p.c b = p.charge x) :
    pushed (pushed f) x = f (push a (push b x)) + f (push b (push a x)) := by
  have step (u v : D) : f (push u (push v x)) =
      (if u=a then if v=b then f (push a (push b x)) else 0 else 0) +
      (if u=b then if v=a then f (push b (push a x)) else 0 else 0) := by
    by_cases h : u=a ∧ v=b ∨ u=b ∧ v=a
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [hab, Ne.symm hab]
    have hz : f (push u (push v x)) = 0 := by
      by_contra hne
      exact h (p.same_pair hab ((p.prefix_pair hf hne).trans he.symm))
    rw [hz]
    split_ifs <;> simp_all
  have h1 (v : D) : (∑ u, f (push u (push v x))) =
      (if v=b then f (push a (push b x)) else 0) +
      (if v=a then f (push b (push a x)) else 0) := by
    have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun u _ => step u v)
    rw [hh, Finset.sum_add_distrib]
    simp
  simp only [pushed,h1,Finset.sum_add_distrib]
  simp

lemma head_swap (ih : p.TestsFace (n+1)) {f : Table K (n+2)}
    (hf : p.OnFace f) (h : p.shallow f) (a b : D) (x : Word n) :
    f (push a (push b x)) = f (push b (push a x)) := by
  by_cases hab : a=b
  · rw [hab]
  by_cases he : p.c a + p.c b = p.charge x
  · have h0 := ih _ (p.collapse_face hf) (p.collapse_shallow hf h)
    have hz : p.charge x * pushed (pushed f) x = 0 := by
      rw [← p.collapse_sum]; simp [pushed, h0]
    have hn : p.charge x ≠ 0 := by
      rw [← he,ne_eq,p.add_zero_iff]
      exact fun he' => hab (p.injective he')
    rw [p.pair_sum hf x hab he] at hz
    exact (p.add_zero_iff _ _).mp ((mul_eq_zero.mp hz).resolve_left hn)
  · have h1 : f (push a (push b x)) = 0 := Classical.byContradiction fun hh =>
      he (p.prefix_pair hf hh)
    have h2 : f (push b (push a x)) = 0 := Classical.byContradiction fun hh =>
      he ((add_comm _ _).trans (p.prefix_pair hf hh))
    exact h1.trans h2.symm

end Palette
end Xinghan.Boundary
