import MarkBasis

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {u : I → V} {b : I → Bool} {A : V → V → Prop}
variable {f : V → Hue} {T : Tables V} {H E : Finset (V × V)}

def weightedMoments (u : I → V) (T : Tables V) : ℤ :=
  ∑ B : I → Bool, ∑ F : I → Bool, markWeight B F * diskMoment (incidenceGrid B F) u T

lemma band_total (u : I → V) (T : Tables V) :
    (∑ b : I → Bool, bandCount u b T) = (T.card : ℤ) := by
  have r := Finset.sum_fiberwise T (fun f => fun i => (f (u i)).1) (fun _ => (1 : ℤ))
  have e (b : I → Bool) : onBand u b = fun f => (fun i => (f (u i)).1) = b :=
    funext fun f => propext ⟨funext,congrFun⟩
  simp only [bandCount,e]
  simpa using r

variable [Fintype V]

theorem count_by_marks (z : diskOrderOn E u) :
    weightedMoments u (validRows E) = ((validRows E).card : ℤ) := by
  rw [weightedMoments,←band_total u]
  simp only [moment_expansion,fixed_expansion,Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext B
    rw [Finset.sum_comm]
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ) (t:=diskTypes E u)
    (f:=fun b Q => if firstFixed Q b then diskCoeff E u Q else (0:ℤ))]
  apply Finset.sum_congr rfl
  intro Q q
  have e := congrArg (fun t : ℤ => t * diskCoeff E u Q) (mark_basis (disk_member z q))
  simpa only [Finset.sum_mul,mul_assoc,ite_mul,one_mul,zero_mul] using e

end Xinghan.Plane
