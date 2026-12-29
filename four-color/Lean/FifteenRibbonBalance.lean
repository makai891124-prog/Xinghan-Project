import FifteenRibbonTest

/-!
用连通与沿路奇偶替换参考指数。判据的陈述中只留下实际图、匹配边、代表和点数，没有着色参数。
-/
namespace Xinghan.Marked.Ribbon

open Q Needle Compass

variable {E : Type} {fs : List (Star E)} {M L T s : List E}
variable {x y z u v : E} {b c d : E → P}
variable [DecidableEq E]

/-- Alternating sign chosen solely by a path from the root. -/
noncomputable def sign (fs : List (Star E)) (M : List E) (x y : E) : P := by
  classical
  exact if Group fs M x y then
    if Route (Next fs M) turnBit x y false then .a else .b
  else .z

noncomputable def net (fs : List (Star E)) (M : List E) (x : E) (d : E → P) :=
  charge (names fs) (fun y => d y * sign fs M x y)

theorem on_path (g : Realizes fs M b) {r : Bool}
    (t : Route (Next fs M) turnBit x y r) :
    b y = if r then -b x else b x := by
  induction t with
  | stay => rfl
  | @next u v r t e ih =>
    rw [(alternate g e).2,ih,valid_turn e]
    cases r <;> simp

theorem sign_root (fs : List (Star E)) (M : List E) (x : E) : sign fs M x x=P.a := by
  classical
  rw [sign,ite_eq_left (here fs M x),ite_eq_left (Route.stay _)]

theorem sign_off (t : ¬Group fs M x y) : sign fs M x y=.z := by
  classical
  rw [sign,ite_eq_right t]

theorem factor_sign (g : Realizes fs M b) (x y : E) :
    only fs M x b y=sign fs M x y * b x := by
  classical
  by_cases f : Group fs M x y
  · rw [only_yes f,sign,ite_eq_left f]
    split
    · rename_i t; rw [atimes,on_path g t];rfl
    rename_i h
    obtain ⟨r,p⟩ := f
    cases r
    · exact False.elim (h p)
    rw [btimes,on_path g p];rfl
  rw [only_no f,sign_off f,ztimes]

omit [DecidableEq E] in
theorem times_assoc (u v w : P) : u * (v*w)=u*v*w := by
  cases u <;> cases v <;> cases w <;> rfl

omit [DecidableEq E] in
theorem charge_scale (s : List E) (f : E → P) (t : P) :
    charge s (fun y => f y * t) = charge s f * t := by
  induction s with
  | nil => rfl
  | cons x s ih => rw [charge,charge,ih,distp]

theorem factor_sum (g : Realizes fs M b) (d : E → P) (x : E) :
    balance fs M x b d = net fs M x d * b x := by
  rw [balance,net,← charge_scale]
  exact congrArg (charge _) (funext fun y => by rw [factor_sign g,times_assoc])

theorem criterion (m : Matching fs M) (a : Roots fs M L) (d : E → P) :
    Needle.pool (score fs) M d=1 ↔ Even fs M ∧ ∀ x ∈ L, net fs M x d≠.z := by
  have good {b : E → P} (g : Realizes fs M b) (x : E) (t : x∈L) :
      balance fs M x b d≠.z ↔ net fs M x d≠.z := by
    have u := away m g (a.actual x t)
    rw [factor_sum g]
    cases k : b x <;> cases net fs M x d <;> simp [k] at u ⊢ <;> decide
  constructor
  · intro f
    obtain ⟨c,g⟩ := recover m (f.symm ▸ one_nz)
    exact ⟨necessary g,fun x t => (good g _ t).mp ((oriented m g a d).mp f x t)⟩
  rintro ⟨e,u⟩
  obtain ⟨c,g⟩ := (realizable m).mpr e
  exact (oriented m g a d).mpr (fun x t => (good g _ t).mpr (u x t))

end Xinghan.Marked.Ribbon
