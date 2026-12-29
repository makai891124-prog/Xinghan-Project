import FiveParity

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}

variable {u : D → Fifth} {s : D → Bool}


def frequent (a b c : Fifth) : Fifth := if a = b ∨ a = c then a else b
def voice (G : Hypermap D) (u : D → Fifth) (x : D) : Fifth :=
  frequent (u x) (u (G.node x)) (u (G.node (G.node x)))

def signedHit (a x : Fifth) : ℤ :=
  (if x = a then 1 else 0) - (if x = -a then 1 else 0)

def intensity (a x : Fifth) : ℤ := 2 * signedHit a x + signedHit a (2*x)

lemma hit_flip : ∀ a x : Fifth, signedHit a (-x) = -signedHit a x := by decide

lemma intensity_flip (a x : Fifth) : intensity a (-x) = -intensity a x := by
  rw [intensity,intensity,mul_neg,hit_flip,hit_flip]
  omega

lemma local_transfer (a d : Fifth) :
    intensity a d + intensity a d + intensity a (-(d+d)) = 5 * signedHit a d := by
  rw [←two_mul,←two_mul d,intensity_flip,intensity,intensity,show (2:Fifth)*(2*d) = -d from
    (show ∀ x : Fifth, 2*(2*x) = -x by decide) _,hit_flip]
  omega

lemma frequent_rotate {a b c : Fifth} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (eq : a+b+c = 0) : frequent b c a = frequent a b c := by
  have he := eq_neg_of_add_eq_zero_right eq
  rw [he] at hc ⊢
  exact (show ∀ a b : Fifth, a ≠ 0 → b ≠ 0 → -(a+b) ≠ 0 →
    frequent b (-(a+b)) a = frequent a b (-(a+b)) by decide) _ _ ha hb hc

lemma two_equal_transfer (t : Fifth) {a b c : Fifth} (e : a = b) (s : a+b+c = 0) :
    intensity t a + intensity t b + intensity t c = 5 * signedHit t (frequent a b c) := by
  subst b
  rw [frequent,ite_eq_left (Or.inl rfl),eq_neg_of_add_eq_zero_right s,local_transfer]

variable [Fintype D]

lemma voice_turn (hu : Flow5 G u) (h : G.Cubic) (x : D) :
    voice G u (G.node x) = voice G u x := by
  rw [voice,voice,G.cubic_eq h]
  exact frequent_rotate (hu.active _) (hu.active _) (hu.active _) (hu.node x)

omit [Fintype D] in
lemma voice_hit {x : D} (hx : repeated G u x) : voice G u x = u x :=
  ite_eq_left hx

omit [Fintype D] in
theorem node_transfer (hu : Flow5 G u) (a : Fifth) (x : D) :
    intensity a (u x) + intensity a (u (G.node x)) + intensity a (u (G.node (G.node x))) =
      5 * signedHit a (voice G u x) := by
  have he := hu.node x
  have h1 := frequent_rotate (hu.active _) (hu.active _) (hu.active _) he
  have h2 := frequent_rotate (hu.active _) (hu.active _) (hu.active _) (rotate_sum he)
  unfold voice
  rcases linked_pair hu x with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
  · exact two_equal_transfer a e he
  · have ht := two_equal_transfer a e.symm (rotate_sum (rotate_sum he))
    rw [h2,h1,add_assoc,add_comm (intensity a (u (G.node (G.node x))))] at ht
    exact ht
  · have ht := two_equal_transfer a e (rotate_sum he)
    rw [h1,add_comm _ (intensity a (u x)),←add_assoc] at ht
    exact ht

end Xinghan.Plane
