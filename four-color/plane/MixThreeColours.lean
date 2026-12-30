import MixPartner

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Marginal

variable {D I J : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {M : D → Bool} {r s t : D → Pairing.Bit}

open Pairing


variable {a b : ℚ}

lemma two_paints : ∀ a b c d e f : Bool, oneOf a b c → oneOf d e f →
    (a = true → d = false) → (b = true → e = false) → (c = true → f = false) →
    addc (paint c f) (paint b e) = paint a d := by
  intro a b c d e f t u
  rcases t with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    rcases u with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp <;> rfl

def second (a : D → Color) (x : D) := decide (a x = Color2)

lemma second_rule : ∀ a b c : Color, a ≠ Color0 → b ≠ Color0 → c ≠ Color0 →
    addc c b = a →
    oneOf (decide (a = Color2)) (decide (b = Color2)) (decide (c = Color2)) := by
  intro a b c
  cases a <;> cases b <;> cases c <;> simp [oneOf,addc]

omit [Fintype D] in
lemma second_perfect {a : D → Color} (t : Tait G a) : Perfect G (second a) where
  both x := by simp only [second,t.crosses]
  one x := second_rule _ _ _ (t.positive _) (t.positive _) (t.positive _) (t.balance x)

lemma pair_colours (g : Integral (net h) u) (k : Integral (net h) v) (d : Apart u v) :
    Tait G (edgeColors (chosen u) (chosen v)) := by
  have m := chosen_perfect g
  have n := chosen_perfect k
  have e (x) (s : chosen u x = true) : chosen v x = false := by
    simp [chosen,d x (chosen_iff.mp s)]
  constructor
  · intro x
    rw [edgeColors,edgeColors,m.both,n.both]
  · intro x
    rw [edgeColors]
    cases chosen u x <;> cases chosen v x <;> decide
  intro x
  exact two_paints _ _ _ _ _ _ (m.one x) (n.one x) (e _) (e _) (e _)

theorem share_colours (hp : G.PlanarBridgeless) (g : Integral (net h) u) :
    Share h u (1/3) ↔ ∃ a, Tait G a ∧ selected a = chosen u := by
  rw [partner_iff hp g]
  constructor
  · rintro ⟨v,k,d⟩
    refine ⟨_,pair_colours g k d,?_⟩
    funext x
    simp only [selected,edgeColors]
    exact (show ∀ m n : Bool, decide (paint m n = Color1) = m by decide) _ _
  rintro ⟨a,t,y⟩
  refine ⟨_,of_perfect h hp (second_perfect t),?_⟩
  intro x d
  have z := chosen_iff.mpr d
  rw [←y,selected,decide_eq_true_eq] at z
  simp [bitsQ,second,z]

end Marginal

end Xinghan.Plane
