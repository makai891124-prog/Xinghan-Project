import FifteenRibbonFinish

/-!
先汇总匹配边上的所有点数。汇总不为零时必有参考实现。对任一实现，逐组符号和判据都给出同一个答案。
-/
namespace Xinghan.Marked.Ribbon

open Q Needle Compass

variable {E : Type} {fs : List (Star E)} {M L T s : List E}
variable {x y z u v : E} {b c d : E → P}
variable [DecidableEq E]

theorem pooled_bit (fs : List (Star E)) (M : List E) (d : E → P) :
    Bit (Needle.pool (score fs) M d) := by
  induction M generalizing d with
  | nil => exact Z_bit _ (names_nodup fs) _ (names_cover fs) d
  | cons x M ih =>
    rw [Needle.pool]
    exact bit_add (bit_add (ih _) (ih _)) (ih _)

theorem recover (m : Matching fs M) (t : Needle.pool (score fs) M d≠0) :
    ∃ b, Realizes fs M b := by
  apply Classical.byContradiction
  intro h
  have z : Needle.keep fs M = fun _ => 0 := by
    funext c
    exact Classical.byContradiction (fun u => h ⟨c,(kept fs M c).mp u⟩)
  apply t
  rw [exact_pool m.1,partialRead,z,read_zero]

omit [DecidableEq E] in
theorem row_zero (g : Realizes fs M b) :
    row fs M [] b=Needle.keep fs M := by
  funext c
  by_cases e : row fs M [] b c=0
  · rw [e]
    symm
    apply Classical.byContradiction
    intro t
    exact one_nz ((accepted g (L:=[]) ((kept fs M c).mp t) (by simp [Fixes])).symm.trans e)
  obtain ⟨k,a⟩ := info g e
  rw [accepted g k a,Needle.keep,inspect_at M bare _ _ k.2,test_ok _ _ k.1]

theorem oriented (m : Matching fs M) (g : Realizes fs M b)
    (a : Roots fs M L) (d : E → P) :
    Needle.pool (score fs) M d=1 ↔ ∀ x ∈ L, balance fs M x b d≠.z := by
  have t := complete m g (T:=L) (L:=[]) (by simpa using a) d
  rw [value,row_zero g] at t
  rw [←bit_ne (pooled_bit ..),exact_pool m.1]
  exact t

end Xinghan.Marked.Ribbon
