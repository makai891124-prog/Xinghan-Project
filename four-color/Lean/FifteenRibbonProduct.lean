import FifteenRibbonSplit

/-!
将一次两向配对写成读数上的乘法。这个因子恰在本分量的有向点数和为零时消失。
-/
namespace Xinghan.Marked.Ribbon

open Q Needle Compass

variable {E : Type} {fs : List (Star E)} {M L T s : List E}
variable {x y z u v : E} {b c d : E → P}
variable [DecidableEq E]

def value (fs : List (Star E)) (M L : List E) (b d : E → P) :=
  read (names fs) (row fs M L b) d

theorem conjugate (g : Realizes fs M b) (d : E → P) (x : E) (L : List E) :
    read (names fs) (fun c => row fs M (x::L) b (flip fs M x c)) d =
      exp (balance fs M x b d) * value fs M (x::L) b d := by
  let s := names fs
  let f := row fs M (x::L) b
  let u := flip fs M x
  let q := exp (balance fs M x b d)
  let t := fun c => weight s d c * f (u c)
  have a : (fun c => t (u c)) = fun c => q * (weight s d c * f c) := by
    funext c
    unfold t u
    rw [twice]
    by_cases e : f c=0
    · rw [e,mul0,mul0,mul0]
    rw [phase g d e,massoc]
  change read s (fun c => f (u c)) d=q * read s f d
  rw [←read_weight _ (names_nodup fs) _ d,←read_weight _ (names_nodup fs) f d]
  change read s t bare=_
  rw [←read_flip s fs M x t,a,read_scale]

theorem factor (m : Matching fs M) (g : Realizes fs M b) (u : Active fs M x)
    (a : Clear fs M x L) (d : E → P) :
    value fs M L b d =
      (1+exp (balance fs M x b d)) * value fs M (x::L) b d := by
  have k := funext (halves m g u a)
  change read (names fs) (row fs M L b) d=_
  rw [k,read_add,conjugate g,spread,one_mul]
  rfl

omit [DecidableEq E] in
theorem nz_product {x y : Q} : x*y≠0 ↔ x≠0 ∧ y≠0 := by
  constructor
  · intro u
    exact ⟨fun t => u (by rw [t,zero_mul]),fun t => u (by rw [t,mul0])⟩
  rintro ⟨a,b⟩ t
  obtain ⟨z,h⟩ := unitQ x a
  have k := congrArg (fun w => z*w) t
  change z*(x*y)=z*0 at k
  rw [←massoc,prodQ z x,h,one_mul,mul0] at k
  exact b k

theorem factor_live (m : Matching fs M) (g : Realizes fs M b) (u : Active fs M x)
    (a : Clear fs M x L) (d : E → P) :
    value fs M L b d≠0 ↔
      balance fs M x b d≠.z ∧ value fs M (x::L) b d≠0 := by
  rw [factor m g u a,nz_product]
  apply and_congr_left
  intro _
  rw [Ne,add_eq_dark]
  cases balance fs M x b d <;> decide

end Xinghan.Marked.Ribbon
