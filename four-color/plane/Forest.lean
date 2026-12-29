import Trace

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {D : Type} [Fintype D] {G : Hypermap D} {b s : D → Bool}


def binary (G : Hypermap D) (s : D → Bool) (sym : ∀ x, diff G s (G.edge x) = diff G s x) :
    Moves G Bool where
  e x t := diff G s x ^^ t
  n _ t := t
  f x t := diff G s x ^^ t
  triangle x t := by simp [sym]

theorem binary_flat (h : G.Plain) (sym : ∀ x, diff G s (G.edge x) = diff G s x) :
    (binary G s sym).Flat := by
  constructor
  · apply return_two (fun x => G.plainP.mp h x (Set.mem_univ x))
    intro x t
    change (diff G s (G.edge x) ^^ (diff G s x ^^ t)) = t
    simp [sym]
  · exact stay _
  · apply by_labels (fun x t => s x ^^ t)
    · intro x a t e
      exact (show ∀ a b c : Bool, (a ^^ b) = (a ^^ c) → b = c by decide) _ _ _ e
    · intro x t
      change (s (G.face x) ^^ ((s x ^^ s (G.face x)) ^^ t)) = (s x ^^ t)
      exact (show ∀ a b t : Bool, (b ^^ ((a ^^ b) ^^ t)) = (a ^^ t) by decide) _ _ _

/-- A single active edge can be toggled, leaving all other active edges
    unchanged. Inactive-edge values may change. -/
theorem single_switch (hp : G.Planar) (h : G.Plain) (ht : Spans G b) (x : D) :
    ∃ k : D → Bool, (∀ t, k (G.node t) = k t) ∧
      ∀ t, free G b t → k (G.edge t) = (pair x (G.edge x) t ^^ k t) := by
  obtain ⟨u,s,hu⟩ := path_trace h (ht x)
  have sym (t : D) : diff G s (G.edge t) = diff G s t := by
    rw [hu.rule,hu.rule,hu.symmetric]
    have he : G.edge t = x ↔ t = G.edge x := by
      rw [← G.edgeI.eq_iff (a := t) (b := G.edge x),G.plain_eq h]
    unfold pair bit
    simp only [he,G.edgeI.eq_iff]
    rw [Bool.xor_comm (decide (t = G.edge x))]
  obtain ⟨k,hk⟩ := (binary G s sym).integrate hp (binary_flat h sym)
  refine ⟨k,fun t => hk.node t,?_⟩
  intro t hf
  have e : k (G.edge t) = (diff G s t ^^ k t) := hk.edge t
  rw [hu.rule,hu.away _ hf] at e
  simpa using e

/-- Arbitrary prescribed reversals on the active edges lift simultaneously
    to binary node states, with no compatibility assumption besides symmetry. -/
theorem forest_assignment (hp : G.Planar) (h : G.Plain) (ht : Spans G b)
    (r : D → Bool) (hr : ∀ x, r (G.edge x) = r x) :
    ∃ k : D → Bool, (∀ x, k (G.node x) = k x) ∧
      ∀ x, free G b x → k (G.edge x) = (r x ^^ k x) := by
  suffices hv : ∀ A : Finset D, ∃ k : D → Bool, (∀ x, k (G.node x) = k x) ∧
      ∀ x ∈ A, free G b x → k (G.edge x) = (r x ^^ k x) by
    obtain ⟨k,hk,hv⟩ := hv Finset.univ
    exact ⟨k,hk,fun x => hv x (Finset.mem_univ x)⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => false,fun _ => rfl,by simp⟩
  | @insert x A hx ih =>
    obtain ⟨k,hk,hv⟩ := ih
    by_cases good : free G b x → k (G.edge x) = (r x ^^ k x)
    · refine ⟨k,hk,?_⟩
      intro t hm
      rcases Finset.mem_insert.mp hm with rfl|hm
      · exact good
      · exact hv t hm
    have wrong : k (G.edge x) ≠ (r x ^^ k x) := fun e => good fun _ => e
    obtain ⟨j,hj,he⟩ := single_switch hp h ht x
    refine ⟨fun t => j t ^^ k t,fun t => by simp only [hj,hk],?_⟩
    intro t hm hf
    simp only [he _ hf]
    rcases Finset.mem_insert.mp hm with h1|hm
    · subst t
      have hx' : x ≠ G.edge x := ((G.plainP.mp h x (Set.mem_univ x)).2).symm
      have pe : pair x (G.edge x) x = true := by simp [pair,bit,hx']
      rw [pe]
      exact (show ∀ a b c d : Bool, c ≠ (d ^^ b) →
        ((true ^^ a) ^^ c) = (d ^^ (a ^^ b)) by decide) _ _ _ _ wrong
    · have tx : t ≠ x := fun e => hx (e ▸ hm)
      have ty : t ≠ G.edge x := by
        intro e
        subst t
        have eq := hv _ hm hf
        rw [G.plain_eq h,hr] at eq
        exact wrong ((show ∀ a b c : Bool, a = (b ^^ c) → c = (b ^^ a) by decide) _ _ _ eq)
      have pe : pair x (G.edge x) t = false := by simp [pair,bit,tx,ty]
      rw [pe,hv t hm hf]
      exact (show ∀ a b c : Bool, ((false ^^ a) ^^ (b ^^ c)) = (b ^^ (a ^^ c)) by decide) _ _ _

end Xinghan.Plane
