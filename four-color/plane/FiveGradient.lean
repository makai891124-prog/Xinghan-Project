import FiveFlow

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}


structure Five (G : Hypermap D) (k : D → Fifth) : Prop where
  apart : ∀ x, k (G.edge x) ≠ k x
  same : ∀ x, k (G.face x) = k x

def diff5 (G : Hypermap D) (k : D → Fifth) (x : D) := k (G.edge x) - k x

def opposite5 (G : Hypermap D) (k : D → Fifth) (x : D) :=
  decide (k (G.edge x) = -k x)

def include4 : Color → Fifth
  | Color0 => 1
  | Color1 => -1
  | Color2 => 2
  | Color3 => -2

lemma exclude_zero : ∀ a, include4 a ≠ 0 := by decide
lemma inject_four : Injective include4 :=
  fun {a b} => (show ∀ a b, include4 a = include4 b → a = b by decide) a b

lemma three_of_four : ∀ a b c : Fifth, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a ≠ b → b ≠ c → c ≠ a →
    oneOf (decide (c = -a)) (decide (a = -b)) (decide (b = -c)) := by
  unfold oneOf
  decide

lemma slope_opposite : ∀ a b c : Fifth, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a ≠ b → b ≠ c → c ≠ a → c = -a → c-a = a-b ∨ c-a = b-c := by decide

variable [Fintype D] {k : D → Fifth}

lemma Five.back (hk : Five G k) (x : D) : k (G.edge (G.node x)) = k x := by
  rw [← hk.same (G.edge (G.node x)),G.nodeK]

lemma Five.third (hk : Five G k) (h : G.Cubic) (x : D) :
    k (G.edge x) = k (G.node (G.node x)) := by
  have ht := hk.back (G.node (G.node x))
  rwa [G.cubic_eq h] at ht

lemma Five.next (hk : Five G k) (x : D) : k x ≠ k (G.node x) :=
  (hk.back x) ▸ hk.apart (G.node x)

theorem flow_gradient (h : G.PlainCubic) (hk : Five G k) : Flow5 G (diff5 G k) := by
  constructor
  · intro x
    exact sub_ne_zero.mpr (hk.apart x)
  · intro x
    rw [diff5,diff5,G.plain_eq h.plain,neg_sub]
  · intro x
    unfold diff5
    rw [hk.back,hk.back,hk.third h.cubic,sub_add_sub_cancel,sub_add_sub_cancel,sub_self]

theorem opposite_match (h : G.PlainCubic) (hk : Five G k) (hm : ∀ x, k x ≠ 0) :
    Match5 G (diff5 G k) (opposite5 G k) := by
  have far (x : D) : k (G.node (G.node x)) ≠ k x := by
    rw [← hk.third h.cubic]
    exact hk.apart x
  constructor
  · intro x
    simp only [opposite5,G.plain_eq h.plain]
    exact (show ∀ a b : Fifth, decide (a = -b) = decide (b = -a) by decide) _ _
  · intro x
    unfold opposite5
    rw [hk.back,hk.back,hk.third h.cubic]
    exact three_of_four _ _ _ (hm _) (hm _) (hm _) (hk.next _) (hk.next _) (far x)
  · intro x h1
    rw [opposite5,decide_eq_true_eq,hk.third h.cubic] at h1
    unfold repeated diff5
    rw [hk.back,hk.back,hk.third h.cubic]
    exact slope_opposite _ _ _ (hm _) (hm _) (hm _) (hk.next _) (hk.next _) (far x) h1

/-- The right side allows all five labels to occur. The construction
    from a known four-colouring omits zero. -/
theorem five_iff (hp : G.Planar) (h : G.PlainCubic) :
    G.FourColorable ↔ ∃ k s, Five G k ∧ Match5 G (diff5 G k) s := by
  constructor
  · rintro ⟨t,ht⟩
    have hk : Five G (include4 ∘ t) :=
      ⟨fun x e => ht.1 x (inject_four e),fun x => congrArg include4 (ht.2 x)⟩
    exact ⟨_,_,hk,opposite_match h hk (fun x => exclude_zero _)⟩
  · rintro ⟨k,s,hk,hs⟩
    exact from_five hp h (flow_gradient h hk) hs

end Xinghan.Plane
