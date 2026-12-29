import FrameMap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {R I : Type} {p q r : I → Digit} {a b : Digit}


/-- Linear equations in separate squared coordinates cannot separate a
    signed frame from the all-ones vector. The equality of constants is
    essential here. -/
theorem frame_tests [Fintype I] (h : SignedFrame p q r) (y : I → Digit) (d : Digit)
    (h1 : dot y (shade p) = d) (h2 : dot y (shade q) = d) (h3 : dot y (shade r) = d) :
    dot y (fun _ => 1) = d := by
  have hz : (fun _ => 1) = shade q - shade p + shade r := by
    funext i
    rw [Pi.add_apply,Pi.sub_apply,sub_eq_add_neg,add_comm (shade q i)]
    exact (h i).symm
  rw [hz,dot_add_right,dot_sub_right,h1,h2,h3,sub_self,zero_add]

/-- The three retained rows of the first six-switch matrix in six.py,
    after reducing the integer coefficients modulo three. -/
def sixRows (a b c d e f : Digit) : Prop :=
  c-e+f = 0 ∧ -a-d-e+f = 0 ∧ -b+d-f = 0

lemma six_solve {a b c d e f : Digit} (h : sixRows a b c d e f) :
    a = -b-e ∧ c = e-f ∧ d = b+f := by
  obtain ⟨hc,ha,hd⟩ := h
  have sd := (show ∀ b d f : Digit, -b+d-f = 0 → d = b+f by decide) b d f hd
  rw [sd] at ha
  refine ⟨?_,?_,sd⟩
  · have q : -(b+f)-e+f = -b-e := (show ∀ b e f : Digit, -(b+f)-e+f = -b-e by decide) b e f
    rw [← q,sub_eq_add_neg]
    rw [sub_eq_add_neg,sub_eq_add_neg,add_assoc,add_assoc,←add_assoc (-(b+f))] at ha
    exact (show ∀ a t : Digit, -a+t = 0 → a = t by decide) a _ ha
  · exact (show ∀ c e f : Digit, c-e+f = 0 → c = e-f by decide) _ _ _ hc

def crosses (A B C D E F : Digit) : Prop :=
  (B+E-A)*(C-E-F) = (B+F-D)*E

lemma pair_product (b e f : Digit) : b * e * (e*f) = b * f * (e*e) := by
  rw [mul_comm e f,mul_assoc,mul_left_comm e f,mul_assoc]

theorem common_witness {a b c d e f : Digit} (h : sixRows a b c d e f) :
    crosses (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) := by
  obtain ⟨rfl,rfl,rfl⟩ := six_solve h
  unfold crosses
  rw [(show ∀ b e : Digit, b*b+e*e-(-b-e)*(-b-e) = b*e by decide),
    (show ∀ e f : Digit, (e-f)*(e-f)-e*e-f*f = e*f by decide),
    (show ∀ b f : Digit, b*b+f*f-(b+f)*(b+f) = b*f by decide)]
  exact pair_product _ _ _

theorem six_no_live {a b c d e f : Digit} (h : sixRows a b c d e f)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) :
    False := by
  have hq := common_witness h
  have u : ∀ x : Digit, x ≠ 0 → x*x = 1 := by decide
  rw [u a ha,u b hb,u c hc,u d hd,u e he,u f hf] at hq
  exact (by unfold crosses;decide : ¬ crosses 1 1 1 1 1 1) hq

end Xinghan.Plane
