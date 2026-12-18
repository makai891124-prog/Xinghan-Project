import TurnLaw
import UnitFrame

/-!
Exact finite experiments. Absolute determinants are lattice indices when
nonzero, with zero used to mark singularity. In the time-weighted criterion
we use the same law of reuse counts in both branches.
-/
open Fourth Sixth.Response
namespace Seventh.Turn

theorem count_law (T : Op) :
    T^2 = -1 ↔
    |det (plus T 1)| = 2 ∧ |det (minus T 1)| = 2 ∧ |det (plus T 2)| = 5 := by
  rw [det_plus,det_minus,det_plus]
  constructor
  · intro h
    obtain ⟨hd,ht⟩ := square_trace h
    norm_num [hd,ht]
  · rintro ⟨h,k,l⟩
    have split (z : ℤ) (n : ℤ) (ha : |z| = n) : z = n ∨ z = -n := by
      rcases le_total 0 z with hp|hp
      · exact Or.inl ((abs_of_nonneg hp).symm.trans ha)
      · rw [abs_of_nonpos hp] at ha
        right; omega
    replace h := split _ _ h
    replace k := split _ _ k
    replace l := split _ _ l
    norm_num at h k l
    have hd : det T = 1 := by omega
    have ht : tr T = 0 := by omega
    rw [cayley,hd,ht,one_zsmul,zero_zsmul,zero_sub]

theorem gap (T : Op) (m : ℤ) :
    |det (plus T m)|^2 - |det (minus T m)|^2 =
      4 * m * (m^2 + det T) * tr T := by
  rw [sq_abs,sq_abs,det_plus,det_minus]
  ring

theorem weighted_gap {ι : Type} [Fintype ι] (T : Op) (m : ι → ℤ) (w : ι → ℝ) :
    (∑ i, w i * ((|det (plus T (m i))|:ℝ)^2 - (|det (minus T (m i))|:ℝ)^2)) =
    (∑ i, w i * (4 * (m i:ℝ) * ((m i:ℝ)^2 + det T))) * (tr T:ℝ) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc]
  congr 1
  exact_mod_cast gap T (m i)

theorem weighted_law {ι : Type} [Fintype ι] (T : Op)
    (m : ι → ℤ) (hm : ∀ i, 2 ≤ m i) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∃ i, 0 < w i) :
    T^2 = -1 ↔ Function.Surjective T ∧ Function.Injective (plus T 1) ∧
    (∑ i, w i * (|det (plus T (m i))|:ℝ)^2) =
    (∑ i, w i * (|det (minus T (m i))|:ℝ)^2) := by
  rw [← sub_eq_zero (a := ∑ i, w i * (|det (plus T (m i))|:ℝ)^2),← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [weighted_gap]
  constructor
  · intro h
    exact ⟨square_surj h,(both_injective h 1).1,by simp [(square_trace h).2]⟩
  · rintro ⟨hs,hp,he⟩
    have hd := det_unit hs
    have hn (i : ι) : 0 < 4 * (m i:ℝ) * ((m i:ℝ)^2 + det T) := by
      have hi : 2 ≤ (m i:ℝ) := by exact_mod_cast hm i
      have hd' : -1 ≤ (det T:ℝ) := by exact_mod_cast (show -1 ≤ det T by omega)
      exact mul_pos (by linarith) (by nlinarith)
    obtain ⟨j,hj⟩ := hw'
    have hs' : 0 < ∑ i, w i * (4 * (m i:ℝ) * ((m i:ℝ)^2 + det T)) :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (hn i).le)
        ⟨j,Finset.mem_univ _,mul_pos hj (hn j)⟩
    have ht : tr T = 0 := by exact_mod_cast (mul_eq_zero.mp he).resolve_left hs'.ne'
    exact (balance_law T (m:=2) (by decide)).2
      ⟨hs,hp,(balance_identity T (m:=2) (by decide)).2 (Or.inl ht)⟩

def hex : Op := byCols (0,1) (-1,1)
def pell : Op := byCols (2,1) (1,0)
def flip : Op := byCols (0,1) (1,0)
def dilated : Op := byCols (0,1) (-2,0)

theorem hex_apply (x : Site) : hex x = (-x.2,x.1+x.2) := by
  change x.1 • ((0,1):Site) + x.2 • ((-1,1):Site) = _
  ext <;> simp

theorem hex_law : hex ^ 2 = hex - 1 := by
  rw [cayley]
  have hd : det hex = 1 := by decide
  have ht : tr hex = 1 := by decide
  rw [ht,hd,one_zsmul,one_zsmul]

theorem hex_cubic : hex^3 = -1 := by
  rw [show 3 = 2+1 by rfl,pow_succ,hex_law,sub_mul,one_mul,←sq,hex_law]
  abel

theorem hex_reversible : Function.Surjective hex := by
  intro x
  refine ⟨(x.1+x.2,-x.1),?_⟩
  rw [hex_apply]
  ext <;> simp

theorem hex_tests :
    Function.Injective (plus hex 1) ∧ Function.Injective (minus hex 1) ∧
    hex^2 ≠ -1 ∧ |det (plus hex 2)| = 7 ∧ |det (minus hex 2)| = 3 := by
  have hne : hex^2 ≠ -1 := fun h => (by decide : tr hex ≠ 0) (square_trace h).2
  exact ⟨det_inj (by decide),det_inj (by decide),hne,by decide,by decide⟩

theorem hex_paired (m : ℤ) : det (plus hex m) = det (minus hex (m+1)) := by
  rw [det_plus,det_minus,show tr hex = 1 by decide]
  ring

theorem hex_index (x : Site) : Sixth.Frame.index hex x = x.1^2+x.1*x.2+x.2^2 := by
  change |x.1*(hex x).2 - x.2*(hex x).1| = _
  rw [hex_apply]
  simp only
  rw [abs_of_nonneg (by nlinarith [sq_nonneg (x.1+x.2),sq_nonneg x.1,sq_nonneg x.2])]
  ring

theorem hex_units (x y : ℤ) :
    Sixth.Frame.index hex (x,y) = 1 ↔
    (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1)) ∨
    (x = 1 ∧ y = -1) ∨ (x = -1 ∧ y = 1) := by
  rw [hex_index]
  change x^2+x*y+y^2 = 1 ↔ _
  constructor
  · intro h
    have hx : x = -1 ∨ x = 0 ∨ x = 1 := by
      have ha : 3*x^2 ≤ 4 := by nlinarith [sq_nonneg (x+2*y)]
      have h1 : -1 ≤ x := by by_contra! h'; nlinarith
      have h2 : x ≤ 1 := by by_contra! h'; nlinarith
      omega
    have hy : y = -1 ∨ y = 0 ∨ y = 1 := by
      have ha : 3*y^2 ≤ 4 := by nlinarith [sq_nonneg (y+2*x)]
      have h1 : -1 ≤ y := by by_contra! h'; nlinarith
      have h2 : y ≤ 1 := by by_contra! h'; nlinarith
      omega
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> norm_num at *
  · rintro (⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> norm_num

theorem pell_reversible : Function.Surjective pell := by
  intro x
  refine ⟨(x.2,x.1-2*x.2),?_⟩
  change x.2 • ((2,1):Site) + (x.1-2*x.2) • ((1,0):Site) = _
  ext <;> simp
  ring

theorem pell_tests :
    Function.Injective (plus pell 1) ∧ Function.Injective (minus pell 1) ∧
    |det (plus pell 1)| = 2 ∧ |det (minus pell 1)| = 2 ∧ pell^2 ≠ -1 := by
  exact ⟨det_inj (by decide),det_inj (by decide),by decide,by decide,
    fun h => (by decide : det pell ≠ 1) (square_trace h).1⟩

theorem flip_tests : Function.Surjective flip ∧ flip^2 = 1 ∧
    (∀ m : ℤ, det (plus flip m) = det (minus flip m)) ∧
    ¬ Function.Injective (plus flip 1) := by
  have hh : flip^2 = 1 := by
    rw [cayley,show tr flip = 0 by decide,show det flip = -1 by decide]
    simp
  refine ⟨fun x => ⟨flip x,?_⟩,hh,fun m => ?_,fun hin => ?_⟩
  · change (flip^2 : Op) x = x
    rw [hh]
    rfl
  · rw [det_plus,det_minus,show tr flip = 0 by decide];ring
  · exact (by decide : ((1,0):Site) ≠ (0,1)) (hin (by decide))

theorem dilated_tests :
    dilated^2 = (-2:ℤ) • (1:Op) ∧
    Function.Injective (plus dilated 1) ∧ Function.Injective (minus dilated 1) ∧
    (∀ m : ℤ, det (plus dilated m) = det (minus dilated m)) ∧
    ¬ Function.Surjective dilated := by
  refine ⟨?_,det_inj (by decide),det_inj (by decide),fun m => ?_,
    fun hs => (by decide : ¬(det dilated = 1 ∨ det dilated = -1)) (det_unit hs)⟩
  · rw [cayley,show tr dilated = 0 by decide,show det dilated = 2 by decide]
    simp
  · rw [det_plus,det_minus,show tr dilated = 0 by decide];ring

theorem hex_alternating (m : ℤ) :
    plus hex m * minus hex (m+1) = (m^2+m+1) • (1:Op) := by
  have hm : minus hex (m+1) = minus hex m + 1 := by
    unfold minus
    simp
    abel
  rw [hm,mul_add,mul_one,opposite,hex_law]
  unfold plus
  apply AddMonoidHom.ext
  intro x
  change (m^2 • x - (hex x - x)) + (m • x + hex x) = (m^2+m+1) • x
  rw [add_smul,add_smul,one_smul]
  abel

/-- Cofactor operation. For an orientation-preserving integral automorphism
this is undoing T, whereas -T negates its output. -/
def undo (T : Op) : Op := tr T • (1:Op) - T

theorem undo_left (T : Op) : undo T * T = det T • (1:Op) := by
  unfold undo
  rw [sub_mul,smul_mul_assoc,one_mul,← sq,cayley]
  abel

theorem undo_right (T : Op) : T * undo T = det T • (1:Op) := by
  have he : T * (tr T • (1:Op)) = tr T • T := by
    apply AddMonoidHom.ext
    intro x
    exact map_zsmul T _ _
  unfold undo
  rw [mul_sub,he,←sq,cayley]
  abel

theorem rev_is_neg (T : Op) (h : det T = 1) :
    undo T = -T ↔ T^2 = -1 := by
  constructor
  · intro he
    have ha := undo_left T
    have ht : -T * T = -(T * T) := rfl
    rw [he,h,one_smul,ht,←sq] at ha
    rw [← neg_neg (T^2),ha]
  · intro hs
    rw [undo,(square_trace hs).2,zero_zsmul,zero_sub]

theorem undo_return (T : Op) (m : ℤ) :
    plus T m * plus (undo T) m = (m^2 + m * tr T + det T) • (1:Op) := by
  have he : T * (m • (1:Op)) = m • T := by
    apply AddMonoidHom.ext
    intro x
    exact map_zsmul T _ _
  unfold plus
  rw [add_mul,mul_add,mul_add,smul_mul_assoc,one_mul,smul_mul_assoc,one_mul,
    he,undo_right]
  unfold undo
  apply AddMonoidHom.ext
  intro x
  change m • (m • x) + m • (tr T • x - T x) + (m • T x + det T • x) =
    (m^2 + m * tr T + det T) • x
  rw [add_smul,add_smul,sq,mul_smul,mul_smul,smul_sub]
  abel

/-- Two adaptive absolute-count queries along the square-answer transcript can
always be imitated. No assumption of invertibility is made on the competitor. -/
theorem two_counts_fail (a b : ℤ) :
    ∃ T : Op, T^2 ≠ -1 ∧ |det (plus T a)| = a^2+1 ∧ |det (plus T b)| = b^2+1 := by
  let T := byCols (0,1) (1-2*a*b,-2*(a+b))
  have he : T (1,0) = (0,1) := by
    change (1:ℤ) • ((0,1):Site) + (0:ℤ) • ((1-2*a*b,-2*(a+b)):Site) = _
    simp
  have hf : T (0,1) = (1-2*a*b,-2*(a+b)) := by
    change (0:ℤ) • ((0,1):Site) + (1:ℤ) • ((1-2*a*b,-2*(a+b)):Site) = _
    simp
  have ht : tr T = -2*(a+b) := by rw [tr,he,hf];simp
  have hd : det T = 2*a*b-1 := by rw [det,he,hf];simp
  refine ⟨T,?_,?_,?_⟩
  · intro h
    obtain ⟨h₁,h₂⟩ := square_trace h
    have hab : b = -a := by omega
    rw [hab] at hd
    nlinarith [sq_nonneg a]
  · rw [det_plus,ht,hd,show a^2+a*(-2*(a+b))+(2*a*b-1) = -(a^2+1) by ring,
      abs_neg,abs_of_nonneg (by positivity)]
  · rw [det_plus,ht,hd,show b^2+b*(-2*(a+b))+(2*a*b-1) = -(b^2+1) by ring,
      abs_neg,abs_of_nonneg (by positivity)]

end Seventh.Turn
