import ArcRows

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {u : I → V} {b : I → Bool} {A : V → V → Prop}
variable {f : V → Hue} {T : Tables V} {H E : Finset (V × V)}

lemma moment_bound (P : I → I → Prop) (u : I → V) (T : Tables V) :
    (diskMoment P u T).natAbs ≤ T.card := by
  have q (f : V → Hue) : -1 ≤ diskRead P u f ∧ diskRead P u f ≤ 1 := by
    rw [diskRead]
    split
    next =>
      rcases sign_cases (pulse_square P (fun i => (f (u i)).2 = true)) with r|r <;>
        rw [r] <;> decide
    next => decide
  have r : ∑ _f ∈ T, (-1 : ℤ) ≤ diskMoment P u T :=
    Finset.sum_le_sum fun f _ => (q f).1
  have s : diskMoment P u T ≤ ∑ _f ∈ T, (1 : ℤ) :=
    Finset.sum_le_sum fun f _ => (q f).2
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,mul_neg] at r s
  omega

variable [Fintype V]

theorem disk_lower_bound (z : diskOrderOn E u) (e : followsRim E u)
    (first : ∀ k, i ≤ k) (last : ∀ k, k ≤ j) (p : leadingDisk E u P) :
    (diskCoeff E u P).natAbs ≤ (linkedRows E (u i) (u j)).card := by
  rw [←highest_moment z p,moment_on_linked z e (disk_member z p.1) first last]
  exact moment_bound _ _ _

end Xinghan.Plane
