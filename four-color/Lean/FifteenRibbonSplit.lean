import FifteenRibbonFilter

/-!
把当前自由分量两种方向配成一对。两项之比等于该分量上带符号的点数对应的三次单位根。
-/
namespace Xinghan.Marked.Ribbon

open Q Needle Compass

variable {E : Type} {fs : List (Star E)} {M L T s : List E}
variable {x y z u v : E} {b c d : E → P}
variable [DecidableEq E]

theorem opposite {j t : P} (h : j≠.z) (e : t≠.z) :
    (t=j ∧ -t≠j) ∨ (t≠j ∧ -t=j) := by
  cases j <;> cases t <;> simp_all [show -P.a=P.b from rfl,show -P.b=P.a from rfl]

theorem halves (m : Matching fs M) (g : Realizes fs M b) (u : Active fs M x)
    (a : Clear fs M x L) (c : E → P) :
    row fs M L b c =
      row fs M (x::L) b c + row fs M (x::L) b (flip fs M x c) := by
  rw [slot_filter g,slot_filter g,stays m g u a,flip_yes (here ..)]
  by_cases s : row fs M L b c=0
  · simp [s]
  have k := (info g s).1
  rcases opposite (away m g u) (away m k u) with ⟨t,h⟩|⟨t,h⟩
  · rw [ite_eq_left t,ite_eq_right h,add0]
  rw [ite_eq_right t,ite_eq_left h,zero_add]

/-- One freely reversible component contributes one alternating sum modulo three. -/
noncomputable def only (fs : List (Star E)) (M : List E) (x : E) (b : E → P) (y : E) : P := by
  classical
  exact if Group fs M x y then b y else .z

noncomputable def balance (fs : List (Star E)) (M : List E) (x : E) (b d : E → P) :=
  charge (names fs) (fun y => d y * only fs M x b y)

theorem only_yes (e : Group fs M x y) : only fs M x b y=b y := by
  classical
  simp only [only,ite_eq_left e]

theorem only_no (e : ¬Group fs M x y) : only fs M x b y=.z := by
  classical
  simp only [only,ite_eq_right e]

theorem switched (g : Realizes fs M b) (u : row fs M (x::L) b c≠0) :
    flip fs M x c = fun y => only fs M x b y + c y := by
  obtain ⟨h,a⟩ := info g u
  funext y
  by_cases e : Group fs M x y
  · have p := component_agree g h e (a _ List.mem_cons_self)
    rw [flip_yes e,only_yes e,p,pp]
  rw [flip_no e,only_no e,pz]

omit [DecidableEq E] in
theorem weight_right (s : List E) (d b c : E → P) :
    weight s d (fun y => b y+c y) = weight s d b * weight s d c := by
  induction s with
  | nil => rfl
  | cons x s ih => rw [weight,weight,weight,distpr,exp_add,ih,swapMul]

omit [DecidableEq E] in
theorem weight_eq (s : List E) (d c : E → P) :
    weight s d c=exp (charge s (fun y => d y * c y)) := by
  induction s with
  | nil => rfl
  | cons x s ih => rw [weight,charge,exp_add,ih]

theorem phase (g : Realizes fs M b) (d : E → P)
    (u : row fs M (x::L) b c≠0) :
    weight (names fs) d (flip fs M x c) =
      exp (balance fs M x b d) * weight (names fs) d c := by
  rw [switched g u,weight_right,weight_eq (names fs) d (only fs M x b)]
  rfl

end Xinghan.Marked.Ribbon
