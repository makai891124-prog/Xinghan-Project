import Families

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {I R : Type}


/-- Integer traces of the two nontrivial additive characters on F₃.
    The second table records their antisymmetric part after normalization. -/
def wave : Digit → ℤ
  | 0 => 2
  | 1 => -1
  | 2 => -1

def phase : Digit → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => -1

def evenSlots : List I → Bool
  | [] => true
  | _ :: l => !evenSlots l

def signal (e : Bool) (x : Digit) := if e then wave x else phase x
def gain (e : Bool) : ℤ := if e then -3 else 1

lemma wave_sum : ∀ a b : Digit, b ≠ 0 → wave a + wave (a+b) + wave (a-b) = 0 := by decide

lemma gain_rule : ∀ (e : Bool) (a b : Digit),
    signal e (a+b) - signal e (a-b) = gain e * (phase b * signal (!e) a) := by decide

lemma gain_live : ∀ e, gain e ≠ 0 := by decide
lemma wave_mod : ∀ a : Digit, (3 : ℤ) ∣ wave a + 1 := by decide

variable [Fintype R]

lemma dot_add_left (a b s : R → Digit) :
    dot (a + b) s = dot a s + dot b s := by
  simp [dot,add_mul,Finset.sum_add_distrib]

lemma dot_add_right (a b s : R → Digit) :
    dot a (b + s) = dot a b + dot a s := by
  simp [dot,mul_add,Finset.sum_add_distrib]

lemma dot_sub_right (a b s : R → Digit) :
    dot a (b - s) = dot a b - dot a s := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]

lemma probe_axis (x : R → Digit) (i : R) : dot (Pi.single i 1) x = x i := by
  unfold dot
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

lemma translate_sum (x : R → Digit) (f : (R → Digit) → ℤ) :
    (∑ y, f (y + x)) = ∑ y, f y :=
  Fintype.sum_equiv (Equiv.addRight x) _ _ (fun _ => rfl)

/-- The sum over all row readings vanishes at every nonzero residue. -/
theorem orthogonal (x : R → Digit) (h : x ≠ 0) : (∑ y, wave (dot y x)) = 0 := by
  have hi : ∃ i, x i ≠ 0 := by
    by_contra hn
    apply h
    exact funext (fun i => not_not.mp (fun e => hn ⟨i,e⟩))
  obtain ⟨i,hi⟩ := hi
  let b : R → Digit := Pi.single i 1
  have add : (∑ y, wave (dot y x + x i)) = ∑ y, wave (dot y x) := by
    have hh := translate_sum b (fun y => wave (dot y x))
    simpa only [dot_add_left,b,probe_axis] using hh
  have sub : (∑ y, wave (dot y x - x i)) = ∑ y, wave (dot y x) := by
    have hh := translate_sum (-b) (fun y => wave (dot y x))
    have hn : dot (-b) x = - x i := by
      rw [← probe_axis x i]
      change dot (-b) x = -dot b x
      simp [dot,Finset.sum_neg_distrib]
    simpa only [dot_add_left,hn,sub_eq_add_neg] using hh
  have zero : (∑ y, (wave (dot y x) + wave (dot y x + x i) + wave (dot y x - x i))) = 0 :=
    Finset.sum_eq_zero fun _ _ => wave_sum _ _ hi
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,add,sub] at zero
  omega

def column (A : R → I → Digit) (i : I) (r : R) := A r i

def visibility (A : R → I → Digit) (l : List I) (y : R → Digit) : ℤ :=
  (l.map (fun i => phase (dot y (column A i)))).prod

def echo (A : R → I → Digit) (l : List I) (x : R → Digit) : ℤ :=
  ∑ y, visibility A l y * signal (evenSlots l) (dot y x)

theorem echo_step (A : R → I → Digit) (i : I) (l : List I) (x : R → Digit) :
    echo A l (x + column A i) - echo A l (x - column A i) =
      gain (evenSlots l) * echo A (i :: l) x := by
  unfold echo
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [dot_add_right,dot_sub_right,← mul_sub,gain_rule]
  simp only [visibility,evenSlots,List.map_cons,List.prod_cons]
  ring

theorem empty_echo (A : R → I → Digit) (x : R → Digit) (h : echo A [] x ≠ 0) :
    x = 0 := by
  by_contra hn
  apply h
  simpa only [echo,visibility,evenSlots,signal,List.map_nil,List.prod_nil,one_mul,
    ite_true] using orthogonal x hn

end Xinghan.Plane
