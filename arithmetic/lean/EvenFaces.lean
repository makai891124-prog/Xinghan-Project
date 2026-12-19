import MixedCore

namespace Xinghan.EvenFaces
open Finset Parity Mixed

variable {N x y z t : ℕ} {w : ℕ →₀ ℚ}

theorem triangle (hw : allowed N w) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hn : N < (x*y*z)^2) :
    readout w {x,y,z} = 1 - readout w {x} - readout w {y} - readout w {z}
      + readout w {x,y} + readout w {x,z} + readout w {y,z} := by
  have hx : x ∉ ({y,z} : Pattern) := by simp [hxy,hxz]
  have hy : y ∉ ({z} : Pattern) := by simp [hyz]
  have hg : N < (∏ q ∈ ({x,y,z} : Pattern), q)^2 := by
    rw [prod_insert hx, prod_insert hy, prod_singleton,← mul_assoc]
    exact hn
  have hu := full_difference hw (insert_nonempty x {y,z}) hg
  have hs : (∑ A ∈ ({x,y,z} : Pattern).powerset, (-1:ℚ)^A.card * readout w A) = 0 := by
    refine Eq.trans ?_ hu
    exact sum_congr rfl fun A h => by rw [wave,ite_eq_left (mem_powerset.mp h)]
  rw [sum_powerset_insert hx] at hs
  simp only [sum_powerset_insert hy] at hs
  have he : ({z} : Pattern).powerset = {∅,{z}} := by
    change (insert z (∅ : Pattern)).powerset = _
    rw [powerset_insert,powerset_empty]
    simp
  simp only [he,sum_insert (show (∅ : Pattern) ∉ ({ {z} } : Finset Pattern) by simp),
      sum_singleton,card_insert_of_notMem hx,card_insert_of_notMem hy,card_singleton,
      card_empty,empty_value hw] at hs
  simp [hxy,hxz] at hs
  linarith

def observe (f : Pattern → ℚ) (x y z t : ℕ) : Fin 11 → ℚ :=
  ![f {x},f {y},f {z},f {t},f {x,y},f {x,z},f {x,t},
     f {x,y,z},f {x,z,t},f {x,y,t},f {y,z,t}]

def coeff : Fin 11 → ℚ := ![3,1,1,1,-2,-2,-2,1,1,1,-1]

structure Data (N x y z t : ℕ) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  xt : x ≠ t
  yz : y ≠ z
  yt : y ≠ t
  zt : z ≠ t
  xyz : N < (x*y*z)^2
  xzt : N < (x*z*t)^2
  xyt : N < (x*y*t)^2
  yzt : N < (y*z*t)^2

theorem signed (hw : allowed N w) (d : Data N x y z t) :
    ∑ i, coeff i * observe (readout w) x y z t i = 2 := by
  have a := triangle hw d.xy d.xz d.yz d.xyz
  have b := triangle hw d.xz d.xt d.zt d.xzt
  have c := triangle hw d.xy d.xt d.yt d.xyt
  have e := triangle hw d.yz d.yt d.zt d.yzt
  norm_num [Fin.sum_univ_succ,coeff,observe]
  linarith only [a,b,c,e]

theorem charge (hw : allowed N w) (d : Data N x y z t) :
    1 ≤ 7 * ∑ i, (observe (readout w) x y z t i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ coeff (observe (readout w) x y z t)
  have hn : ∑ i, (coeff i)^2 = 28 := by norm_num [Fin.sum_univ_succ, coeff]
  rw [hn,signed hw d] at h
  linarith

end Xinghan.EvenFaces
