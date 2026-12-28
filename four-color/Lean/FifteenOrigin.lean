import FifteenBudget

/-!
在环带乘积上区分两个取值点。消去 E₁、E₂ 后，每个正次数项在 E₃ = 0
处消失。这里只形式化这个常数项规则与有限读数，不把整个泡沫函子作为假设。
-/

namespace Xinghan.Marked

variable {E : Type} [DecidableEq E]

/-- The constant term on a product. The natural counts are **not** reduced modulo three
    when checking whether the original total is positive. -/
def productOrigin (s : List E) (fs : List (Star E)) (d : E → Nat) :=
  if s.all (fun x => decide (d x = 0)) then Z s fs bare else 0

theorem product_zero (s : List E) (hs : s.Nodup) (fs : List (Star E)) (h : Covers s fs)
    (v : Star E) (m : v ∈ fs) (d : E → Nat) : productOrigin s fs d = 0 := by
  unfold productOrigin
  rw [bare_vanish s hs fs h v m]
  simp

def thetaNet : List (Star P) := [(.z,.a,.b),(.z,.b,.a)]

theorem theta_mark : score thetaNet (fun x => x) = 1 := by rfl

theorem theta_no_binary (d : P → P) (t : Thin (names thetaNet) d) : score thetaNet d = 0 := by
  have a := t .z (by decide)
  have b := t .a (by decide)
  have c := t .b (by decide)
  have tab : d = fun x => match x with
    | .z => d .z
    | .a => d .a
    | .b => d .b := by funext x; cases x <;> rfl
  rw [tab]
  cases u : d .z <;> cases v : d .a <;> cases w : d .b <;>
    first | exact False.elim (a u) | exact False.elim (b v) | exact False.elim (c w) | rfl

theorem theta_at_origin (d : P → Nat) : productOrigin (names thetaNet) thetaNet d = 0 :=
  product_zero _ (names_nodup _) thetaNet (names_cover thetaNet) _ List.mem_cons_self d

end Xinghan.Marked
